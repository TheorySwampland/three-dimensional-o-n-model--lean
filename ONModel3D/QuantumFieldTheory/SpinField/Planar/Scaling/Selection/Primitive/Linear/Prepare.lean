module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Linear.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Linear.Truncate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Rank

/-! Minimize the order of the determinant over all admissible rows.
Replacing one row expresses the response of an adjugate column as a
minor of the same size. Thus every admissible row vanishes to the
required order on each chosen column, including all force rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Linear

open PowerSeries Selection.Terminal Selection.Rank Selection.Valuation Matrix
open UniqueCFT.Rigidity.Approx (Conv)

variable {ι α : Type} [Fintype ι] [DecidableEq ι] {T : Observation ι α} {a : Arc ι}

def Admissible (T : Observation ι α) (a : Arc ι) (z : ι → α) : Prop :=
  ∀ i, Conv (T.lift a (z i))

theorem minimum_order (h : ∃ z : ι → α, Admissible T a z ∧ (matrix T a z).det ≠ 0) :
    ∃ (k : ℕ) (z : ι → α), Admissible T a z ∧ coeff k (matrix T a z).det ≠ 0 ∧
      ∀ w, Admissible T a w → X^k ∣ (matrix T a w).det := by
  classical
  have he : ∃ k, ∃ z, Admissible T a z ∧ coeff k (matrix T a z).det ≠ 0 := by
    obtain ⟨z,hz,hd⟩ := h
    by_contra! hn
    exact hd (PowerSeries.ext fun k => (hn k z hz).trans (map_zero _).symm)
  obtain ⟨z,hz,hd⟩ := Nat.find_spec he
  refine ⟨Nat.find he,z,hz,hd,fun w hw => X_pow_dvd_iff.mpr fun l hl => ?_⟩
  by_contra hne
  exact Nat.find_min he hl ⟨w,hw,hne⟩

theorem replace_row (T : Observation ι α) (a : Arc ι) (z : ι → α) (j : ι) (p : α) :
    slope T a p ((matrix T a z).adjugate.col j) =
      (matrix T a (Function.update z j p)).det := by
  let b (i : ι) := T.lift a (T.shift p i)
  have he : matrix T a (Function.update z j p) = (matrix T a z).updateRow j b := by
    ext l i
    by_cases h : l = j
    · subst l; simp [matrix,b]
    simp [matrix,Function.update_of_ne h,Matrix.updateRow_ne h]
  rw [he,← cramer_transpose_apply,cramer_eq_adjugate_mulVec,← adjugate_transpose]
  change b ⬝ᵥ (matrix T a z).adjugate.col j = (matrix T a z).adjugate.col j ⬝ᵥ b
  exact dotProduct_comm _ _

theorem prepare (h : ∃ z : ι → α, Admissible T a z ∧ (matrix T a z).det ≠ 0) :
    ∃ (k : ℕ) (z : ι → α) (Q : Matrix ι ι Series) (d : Seriesˣ),
      Admissible T a z ∧ (∀ i j, Conv (Q.adjugate i j)) ∧ Q.det = (X : Series)^k * (d : Series) ∧
      (∀ p, Conv (T.lift a p) → ∀ j, X^k ∣ slope T a p (Q.adjugate.col j)) ∧
      ∀ i j, coeff k (slope T a (z i) (Q.adjugate.col j)) =
        if i = j then constantCoeff (d : Series) else 0 := by
  classical
  obtain ⟨k,z,hz,hd,hm⟩ := minimum_order h
  let M := matrix T a z
  obtain ⟨Q,hQ,hdet,he⟩ := approximate_matrix k M
  have hq : X^k ∣ Q.det := X_pow_dvd_iff.mpr fun l hl =>
    (same_coeff hdet hl.le).trans (X_pow_dvd_iff.mp (hm z hz) l hl)
  obtain ⟨d,hdd⟩ := hq
  have hc : coeff k M.det = constantCoeff d := by
    rw [← same_coeff hdet le_rfl,hdd,coeff_X_pow_mul',ite_eq_left le_rfl,
      Nat.sub_self,coeff_zero_eq_constantCoeff_apply]
  have hu : IsUnit d := isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr (hc ▸ hd))
  have hh (p : α) (j l) (hl : l ≤ k) :
      coeff l (slope T a p (Q.adjugate.col j)) = coeff l (slope T a p (M.adjugate.col j)) := by
    apply same_coeff (k := k) _ hl
    rw [slope,slope,map_sum,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul,map_mul,Matrix.col_apply,Matrix.col_apply,he]
  refine ⟨k,z,Q,hu.unit,hz,hQ,hdd,?_,fun i j => ?_⟩
  · intro p hp j
    have hw : Admissible T a (Function.update z j p) := by
      intro i
      by_cases hij : i = j
      · subst i; rw [Function.update_self]; exact hp
      rw [Function.update_of_ne hij]
      exact hz i
    refine X_pow_dvd_iff.mpr fun l hl => ?_
    rw [hh p j l hl.le,show M = matrix T a z from rfl,replace_row]
    exact X_pow_dvd_iff.mp (hm _ hw) l hl
  rw [hh _ _ _ le_rfl]
  change coeff k ((M * M.adjugate) i j) = _
  rw [mul_adjugate,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
  split
  · rw [mul_one,hc]; rfl
  rw [mul_zero,map_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Linear
end
