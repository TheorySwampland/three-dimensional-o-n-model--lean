module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral.Atypical
import Mathlib.Tactic

/-! Passing from the lattice tail to the mean cost of atypical pendants.
All original coin successes are paid, including skipped observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral

open MeasureTheory LeeYang PhaseDiagram Moderate
open scoped Matrix

variable {I T : Type} [Fintype I] [Fintype T] {N : ℕ+} {a b : Fin N}

open Record (lattice readings continuous_dyadicAction)
open Precise (Config History posterior record)
open Variance (Tame)
variable {β s h p C D ε : ℝ} {k R : ℕ}
local notation "Λ" => DyadicTorus k
local notation "V" => (Fintype.card (DyadicTorus k) : ℝ)

open Domination (block cell card_cube Carried size_sq exists_cube_weight block_full)
open Compare (continuous_coordinate abs_coordinate_le response)

open Filter
open Upper (probability slack)
open scoped Topology
variable {u α L : ℝ}

open Variance (chance chance_mono chance_add chance_const_mul tame_test tame_const)
open Upper (tail atypical)
variable {B r M q : ℝ}

variable {Q : (DyadicTorus k → Bool) → History (DyadicTorus k) N}

theorem atypical_sum (hab : a ≠ b) (w : Pressure.Window β a b k u s h)
    (hQ : Reads a b Q) (hm : level β a b k s h ≤ 1)
    (hs : 4*Real.exp 4*(h+s) ≤ level β a b k s h / 4) (ω : Λ → Bool) (σ : Config Λ N) :
    let H := dyadicAction β a b k s h
    let M := level β a b k s h
    tail M (magnetic hab H Q ω σ) ≤ 2*tickets ω +
      52*response N^2 * ∑ i, outside (M / separation N) (discrepancy hab H Q i ω σ) := by
  intro H M
  have hH : Continuous H := continuous_dyadicAction β a b k s h
  unfold tail tickets
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : ω i = true
  · simp only [hi, ↓reduceIte, mul_one]
    have hx := (sq_le_one_iff_abs_le_one _).mpr (magnetic_abs hab hH Q ω σ i)
    have hm2 : M^2 ≤ 1 := pow_le_one₀ w.mpos.le hm
    refine le_trans ?_ (le_add_of_nonneg_right (by unfold outside; split <;> positivity))
    unfold atypical
    split <;> linarith only [hx,hm2]
  rw [ite_eq_right hi, mul_zero, zero_add]
  have hu : .inr i ∉ Q ω σ := by
    intro hu
    exact hi (by simpa [chosen] using (hQ ω).2.2 σ hu)
  have he : |magnetic hab H Q ω σ i -
      response N * look hab H (foot a i) (Q ω σ) σ| ≤ 2*Real.exp 4*(h+s) :=
    Compare.look_attach hab w.plane w.sle w.hpos.le w.upper (dyadicProjection k) hu a σ
  have hf : |M - response N * mean H (foot a i)| ≤ 2*Real.exp 4*(h+s) := by
    have hm' : mean H (tip a i) = M :=
      Compare.mean_pendant_site β (dyadicProjection k) s h a b i (fun t => t.val a)
    rw [← hm']
    exact Compare.mean_attach hab w.plane w.sle w.hpos.le w.upper (dyadicProjection k) i a
  refine atypical_le (q := response N) w.mpos ?_
  rw [← abs_mul]
  let x := magnetic hab H Q ω σ i
  let y := look hab H (foot a i) (Q ω σ) σ
  let z := mean H (foot a i)
  have hg := abs_le.mp he
  have hh := abs_le.mp hf
  have h₁ := le_abs_self (response N * (y-z))
  have h₂ := neg_le_abs (response N * (y-z))
  change |x-M| ≤ |response N * (y-z)| + M/4
  change -_ ≤ x - response N * y ∧ x - response N * y ≤ _ at hg
  change -_ ≤ M - response N * z ∧ M - response N * z ≤ _ at hh
  change _ ≤ M / 4 at hs
  exact abs_le.mpr ⟨by linarith only [hg.1,hh.2,h₂,hs], by linarith only [hg.2,hh.1,h₁,hs]⟩

theorem tail_chance (hab : a ≠ b) (w : Pressure.Window β a b k u s h)
    (hQ : Reads a b Q) (hm : level β a b k s h ≤ 1)
    (hs : 4*Real.exp 4*(h+s) ≤ level β a b k s h / 4)
    (hp : 0 < p) (hp' : p ≤ 1) (hB : 0 ≤ B)
    (ht : ∀ i, ∀ t ∈ Set.Icc (level β a b k s h / separation N) 1,
      chance p (dyadicAction β a b k s h) (fun ω σ => hit t
        (discrepancy hab (dyadicAction β a b k s h) Q i ω σ)) ≤ B/t^4) :
    let H := dyadicAction β a b k s h
    let M := level β a b k s h
    chance p H (fun ω σ => tail M (magnetic hab H Q ω σ)) ≤
      (2*p + 52*response N^2 * (16*B/(M/separation N)^2))*V := by
  intro H M
  have hH : Continuous H := continuous_dyadicAction β a b k s h
  let r := M/separation N
  let g (i : Λ) (ω : Λ → Bool) (σ : Config Λ N) :=
    outside r (discrepancy hab H Q i ω σ)
  have hg (i ω) : Tame (g i ω) := tame_outside (tame_discrepancy hab hH hQ i) r ω
  have ha (ω : Λ → Bool) : Tame (fun _ : Config Λ N => tickets ω) := tame_const _
  have hb (ω) : Tame (fun σ => ∑ i, g i ω σ) := Precise.tame_sum _ fun i => hg i ω
  have hc := chance_mono hp.le hp' hH (tame_tail hab hH hQ M)
    (fun ω => ((ha ω).const_mul 2).add ((hb ω).const_mul (52*response N^2)))
    (atypical_sum hab w hQ hm hs)
  rw [chance_add hH (fun ω => (ha ω).const_mul _) (fun ω => (hb ω).const_mul _),
    chance_const_mul, chance_const_mul, chance_tickets hH, chance_sum hH hg] at hc
  have hs₀ := separation_ge N
  have hs₁ : 0 < separation N := zero_lt_one.trans_le hs₀
  have h₁ : 0 < r := div_pos w.mpos hs₁
  have h₂ : r ≤ 1 := (div_le_one hs₁).mpr (hm.trans hs₀)
  have h₃ (i : Λ) : chance p H (g i) ≤ 16*B/r^2 :=
    second_tail hp.le hp' hH (tame_discrepancy hab hH hQ i)
      (discrepancy_abs hab hH Q i) hB h₁ h₂ (ht i)
  refine hc.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun i _ => h₃ i)) (by positivity))).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  unfold r
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral
end
