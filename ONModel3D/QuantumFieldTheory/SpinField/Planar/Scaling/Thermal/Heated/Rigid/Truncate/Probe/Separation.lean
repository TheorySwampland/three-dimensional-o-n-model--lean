module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Probe.Spacing

/-! Separated point tests control the mean of every signed word up to a fixed degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Probe

open Critical Filter Finset MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress Stress.Fixed Stress.Fixed.Construction
open Detect (Row freeCube)
open Length.Weak (level level_pos)
open Panel (Point)
open scoped BigOperators

variable {β D N : ℝ} {ν : Collision.State} {m n p r R : ℕ}

variable {l : Observable → ℝ} {δ ε : ℝ}

/-- Pointwise smallness only on separated tuples. -/
def Small (β : ℝ) (l : Observable → ℝ) (r n : ℕ) (N δ : ℝ) : Prop :=
  ∀ m ≤ n, ∀ (i : Fin m → Fin 2) (x : Fin m → Point r), Spaced δ x →
    |l (spin i x)| ≤ δ * N * level β r ^ m

private theorem budget_mono (hD : 0 < D) (hm : m ≤ n) : budget D m ≤ budget D n :=
  add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hm))
    (fun _ _ _ => by unfold Panel.price; positivity))

theorem choose_cut (hD : 0 < D) (p n : ℕ) (hε : 0 < ε) :
    ∃ δ > (0:ℝ), δ ≤ 1 ∧ δ ≤ ε/2 ∧
      ∀ m ≤ n, (m:ℝ)^2 * (27*δ) * budget D (p*m) ≤ (ε/2)^2 := by
  let A := (n:ℝ)^2 * 27 * budget D (p*n)
  have hA : 0 ≤ A := mul_nonneg (by positivity) (zero_le_one.trans (budget_one hD _))
  let δ := min 1 (min (ε/2) ((ε/2)^2 / (A+1)))
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hδ,min_le_left ..,(min_le_right ..).trans (min_le_left ..),fun m hm => ?_⟩
  have hδ' : δ ≤ (ε/2)^2 / (A+1) := (min_le_right ..).trans (min_le_right ..)
  have hB : budget D (p*m) ≤ budget D (p*n) :=
    budget_mono hD (Nat.mul_le_mul_left p hm)
  have hx : (m:ℝ)^2 ≤ (n:ℝ)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hm) 2
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hx (by positivity)) hB
    (zero_le_one.trans (budget_one hD _)) (by positivity)).trans ?_
  rw [show (n:ℝ)^2 * (27*δ) * budget D (p*n) = δ*A by unfold A; ring]
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hδ.le).trans
    ((le_div_iff₀ (by positivity : (0:ℝ) < A+1)).mp hδ')

theorem tuple_mean (hν : Row β ν) (hD : 0 < D) (hr : 1 ≤ r) (hR : 2*r+1 ≤ R)
    (hE : Fits β D r R) (hp : 0 < p) (he : Even p) (hN : 0 ≤ N)
    (hl : Reader β R l) (hb : Strong β p l R N)
    (hδ : 0 < δ) (hu : δ ≤ 1) (hd : 1 ≤ δ * r) (hε : δ ≤ ε/2)
    (hs : Small β l r n N δ) (hm : m ≤ n)
    (hc : (m:ℝ)^2 * (27*δ) * budget D (p*m) ≤ (ε/2)^2)
    (i : Fin m → Fin 2) :
    (𝔼 x : Fin m → Point r, |l (spin i x)|) ≤ ε*N * level β r ^ m := by
  let _ : Nonempty (Point r) := ⟨⟨0,mem_box_norm.mpr (by simp)⟩⟩
  let A := N * level β r ^ m
  have hA : 0 ≤ A := mul_nonneg hN (pow_nonneg (level_pos (Length.in_band hν.band) hr).le _)
  have hstep (x : Fin m → Point r) :
      |l (spin i x)| ≤ δ*A + bad δ x * |l (spin i x)| := by
    by_cases hx : Spaced δ x
    · rw [bad,ite_eq_left hx,zero_mul,add_zero]
      exact (hs m hm i x hx).trans_eq (mul_assoc ..)
    rw [bad,ite_eq_right hx,one_mul]
    exact le_add_of_nonneg_left (by positivity)
  have hh : (𝔼 x : Fin m → Point r, bad δ x * |l (spin i x)|) ≤ ε/2*A := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (hδ.le.trans hε) hA)
    refine (expect_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    simp only [sq_abs]
    refine (mul_le_mul (bad_square hδ hu hd m) (tuple_square hν hD hr hR hE hp he hl hb i)
      (expect_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans ?_
    rw [mul_pow (ε/2),← mul_assoc ((m:ℝ)^2 * (27*δ))]
    exact mul_le_mul_of_nonneg_right hc (sq_nonneg A)
  refine (expect_le_expect fun x _ => hstep x).trans ?_
  rw [expect_add_distrib,Fintype.expect_const]
  exact (add_le_add (mul_le_mul_of_nonneg_right hε hA) hh).trans_eq (by unfold A; ring)

theorem tuple_sum (hν : Row β ν) (hD : 0 < D) (hr : 1 ≤ r) (hR : 2*r+1 ≤ R)
    (hE : Fits β D r R) (hp : 0 < p) (he : Even p) (hN : 0 ≤ N)
    (hl : Reader β R l) (hb : Strong β p l R N)
    (hδ : 0 < δ) (hu : δ ≤ 1) (hd : 1 ≤ δ * r) (hε : δ ≤ ε/2)
    (hs : Small β l r n N δ) (hm : m ≤ n)
    (hc : (m:ℝ)^2 * (27*δ) * budget D (p*m) ≤ (ε/2)^2)
    (i : Fin m → Fin 2) :
    (∑ x : Fin m → Point r, |l (spin i x)|) ≤ ε*N * ((box r).card * level β r)^m := by
  let _ : Nonempty (Point r) := ⟨⟨0,mem_box_norm.mpr (by simp)⟩⟩
  have h := tuple_mean hν hD hr hR hE hp he hN hl hb hδ hu hd hε hs hm hc i
  rw [Fintype.expect_eq_sum_div_card,div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)] at h
  refine h.trans_eq ?_
  simp only [Point,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,Nat.cast_pow,mul_pow]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Probe
end
