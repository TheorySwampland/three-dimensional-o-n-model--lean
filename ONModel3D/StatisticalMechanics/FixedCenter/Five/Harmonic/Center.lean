module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Harmonic.Combination
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Site.Sphere

/-! Easy-plane pressure controls the difference of two coordinate squares.
The negative of a centered planar reading is a positive multiple of the sum
of all centered planar readings in its orthogonal complement. This gives
the positive decomposition of centerstep/repeat.md using just one identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Harmonic

open Finset Filter PhaseDiagram
open Moderate (planar)
open Moderate.Site (continuous_planar sum_sq)

variable {N : ℕ+} {β : ℝ} {a b i j : Fin N}

def easy (a b : Fin N) (s : Spin N) : ℝ := planar a b s - 2 / N

def outside (a b : Fin N) : Finset (Fin N) := (univ.erase a).erase b

theorem outside_card (hij : i ≠ j) : (outside i j).card = N.val - 2 := by
  rw [outside, card_erase_of_mem (mem_erase.mpr ⟨hij.symm, mem_univ _⟩),
    card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  omega

theorem outside_sum (hij : i ≠ j) (s : Spin N) :
    ∑ k ∈ outside i j, (s.val k ^ 2 - 1 / N) = -easy i j s := by
  have hn : (N.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr N.pos.ne'
  rw [outside, sum_erase_eq_sub (mem_erase.mpr ⟨hij.symm, mem_univ _⟩),
    sum_erase_eq_sub (mem_univ _), sum_sub_distrib, sum_sq, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, easy, planar]
  field_simp
  ring

theorem ordered_pair_sum {L : Type*} [DecidableEq L] (S : Finset L) (f : L → ℝ) :
    ∑ i ∈ S, ∑ j ∈ S.erase i, (f i + f j) =
      (2 * (S.card - 1 : ℝ)) * ∑ k ∈ S, f k := by
  have h (i : L) (hi : i ∈ S) : ∑ j ∈ S.erase i, (f i + f j) =
      S.card * f i + ∑ k ∈ S, f k - 2 * f i := by
    rw [sum_erase_eq_sub hi, sum_add_distrib, sum_const, nsmul_eq_mul]
    ring
  rw [sum_congr rfl h, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const,
    nsmul_eq_mul, ← mul_sum]
  ring

theorem easy_outside (hij : i ≠ j) (s : Spin N) :
    ∑ k ∈ outside i j, ∑ l ∈ (outside i j).erase k, easy k l s =
      (2 * ((outside i j).card - 1 : ℝ)) * (-easy i j s) := by
  have he (k l : Fin N) : easy k l s =
      (s.val k ^ 2 - 1 / N) + (s.val l ^ 2 - 1 / N) := by
    rw [easy, planar]
    ring
  rw [← outside_sum hij, ← ordered_pair_sum]
  exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => he k l

theorem easy_upper (hp : Five.PressureBound β a b) : Upper β r (easy a b) := by
  have hf : Continuous (easy a b) := continuous_planar.sub continuous_const
  refine Upper.of_small (by norm_num [r]) hf ?_
  obtain ⟨C, hC, hc⟩ := hp
  refine ⟨C, hC, fun t ht ht1 => ?_⟩
  filter_upwards [hc t ht ht1] with k hk
  exact (Real.log_le_iff_le_exp (moment_pos hf _ _ _)).mp hk

theorem easy_change (hp : Five.PressureBound β a b) (hab : a ≠ b) (hij : i ≠ j) :
    Upper β r (easy i j) := by
  obtain ⟨U, hU⟩ := Moderate.Closure.exists_rotation hij hab
  refine ((easy_upper hp).rotate U).congr fun s => ?_
  change U s.val a ^ 2 + U s.val b ^ 2 - 2 / N = _
  rw [(hU _).1, (hU _).2]
  rfl

theorem easy_negative (hN : 4 ≤ N.val) (hp : Five.PressureBound β a b) (hab : a ≠ b)
    (hij : i ≠ j) : Upper β r (fun s => -easy i j s) := by
  let S := outside i j
  have hS : 1 < S.card := by rw [show S = _ from rfl, outside_card hij]; omega
  have hC : 0 < 2 * (S.card - 1 : ℝ) :=
    mul_pos zero_lt_two (sub_pos.mpr (by exact_mod_cast hS))
  have h : Upper β r (fun s => ∑ k ∈ S, ∑ l ∈ S.erase k, easy k l s) := by
    refine Upper.sum S (fun k s => ∑ l ∈ S.erase k, easy k l s) fun k _ => ?_
    exact Upper.sum _ (easy k) fun l hl => easy_change hp hab (ne_of_mem_erase hl).symm
  refine (h.scale (inv_pos.mpr hC)).congr fun s => ?_
  rw [easy_outside hij]
  exact inv_mul_cancel_left₀ hC.ne' _

/-- The difference of two coordinate squares is a sum of a centered plane
and a negative centered plane, with one common auxiliary axis. -/
theorem second_upper (hN : 4 ≤ N.val) (hp : Five.PressureBound β a b) (hab : a ≠ b)
    (hij : i ≠ j) : Upper β r (second i j) := by
  have hS : 0 < (outside i j).card := by rw [outside_card hij]; omega
  obtain ⟨k, hk⟩ := card_pos.mp hS
  obtain ⟨hkj, hki, _⟩ := (show k ≠ j ∧ k ≠ i ∧ k ∈ univ from by
    simpa only [outside, mem_erase] using hk)
  refine ((easy_change hp hab hki.symm).add (easy_negative hN hp hab hkj.symm)).congr fun s => ?_
  rw [second, easy, easy, planar, planar]
  ring

theorem second_signed (hN : 4 ≤ N.val) (hp : Five.PressureBound β a b) (hab : a ≠ b)
    (hij : i ≠ j) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, |s| ≤ 1 → ∀ᶠ k in atTop,
      Real.log (moment β (second i j) s k) ≤ C * |s| ^ r * Fintype.card (DyadicTorus k) :=
  (second_upper hN hp hab hij).signed
    ((second_upper hN hp hab hij.symm).congr fun _ => by simp [second])

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Harmonic
end
