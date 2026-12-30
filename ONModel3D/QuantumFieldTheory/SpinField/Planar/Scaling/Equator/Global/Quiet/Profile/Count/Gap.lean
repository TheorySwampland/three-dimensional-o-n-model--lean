module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Count.Estimate
import Mathlib.Tactic.Ring

/-! The difference of the actual flux coefficients is the subtraction
in both orders of the two sites. Only the residual divergence is
paid without a power gain on the outer wall. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Count

open NonGaussian Stress.Fixed
open Window.Ramp.Budget.Plan.Scale
open Selection.Observation.Estimate.Single (spin gain gain_pos)

variable {ν : State} {m n r R : ℕ} {A X : Observable} {Y : Fin 3 → Observable}
    {f g w : Site → ℝ} {b e M : ℝ}

private theorem subtract (E : Estimate ν) (hR : 1 ≤ R) (i : Fin 2) (hx : IsBoundedObservable X)
    {u : ℝ} (he : |u| ≤ e) (hp : prediction (X-b • spin i) R ≤ M * leg ν R) :
    prediction (X-(b+u) • spin i) R ≤ (M + E.B*e) * leg ν R := by
  have hi : IsBoundedObservable (spin i) := coordinate_bounded 0 i
  have h := prediction_add_le (hx.sub (hi.smul b)) (hi.smul (-u)) R
  rw [prediction_smul,neg_smul,abs_neg,← sub_eq_add_neg,← sub_add_eq_sub_sub,← add_smul] at h
  have hu := mul_le_mul he (E.predict R hR i) (prediction_nonneg ..) ((abs_nonneg u).trans he)
  rw [add_mul]
  exact h.trans (add_le_add hp (hu.trans_eq (by ring)))

theorem Estimate.remainder (E : Estimate ν) (hr : 1 ≤ r)
    (hy : ∀ j, IsScalarProbe (Y j)) (hs : ∀ j, DependsOn (Y j) (box r : Set Site))
    (w : Site → ℝ) (v : Fin 3 → Site → ℝ) :
    Local ν E.α (4096*r) (Count.remainder r w v Y)
      (E.B * ∑ j, charge r (fun z => w z * v j z) (Y j)) := by
  rw [Finset.mul_sum]
  exact Local.sum E.test _ (fun j _ => E.direct _ hr (hy j) (hs j))

theorem Estimate.gap (E : Estimate ν) (hr : 1 ≤ r)
    (ha : IsScalarProbe A) (ha' : DependsOn A (box r : Set Site))
    (hy : ∀ j, IsScalarProbe (Y j)) (hs : ∀ j, DependsOn (Y j) (box r : Set Site))
    (hf : ∀ z ∉ box m, f z = 0) (hg : ∀ z ∉ box n, g z = 0)
    (hw : ∀ z ∉ annulus r, g z = f z) (v : Fin 3 → Site → ℝ) :
    let b := beta ν (flux m f v Y A) - beta ν (flux n g v Y A)
    let U := E.B * charge r (g-f) A
    let e := E.B * ∑ j, charge r (fun z => (g-f) z * v j z) (Y j)
    |b| ≤ U+e ∧ ∀ R ≥ E.c*(4096*r), ∀ i,
      let P := (U * gain E.α (4096*r) R + E.B*e) * leg ν R
      prediction (mark (layer r (g-f) A) i - b • spin i) R ≤ P ∧
      prediction (opposite r (g-f) A i - b • spin i) R ≤ P := by
  intro b U e
  have hu := E.direct (g-f) hr ha ha'
  have he := E.remainder hr hy hs (g-f) v
  have hb : b = beta ν (layer r (g-f) A) + beta ν (Count.remainder r (g-f) v Y) := by
    unfold b
    rw [← E.test.beta_sub (flux_scalar ha hy ..) (flux_scalar ha hy ..),flux_gap hf hg hw]
    exact E.test.beta_add hu.scalar he.scalar
  rw [hb]
  refine ⟨(abs_add_le _ _).trans (add_le_add hu.bound he.bound),?_⟩
  intro R hR i P
  have h₁ : 4096*r ≤ R := (Nat.le_mul_of_pos_left _ (show 0 < E.c by
    have := E.size; omega)).trans hR
  have h₂ : 1 ≤ R := by omega
  constructor
  · refine subtract E h₂ i (mark_bound hu.scalar.bounded i) he.bound ?_
    exact (hu.outer R h₁ i).trans_eq (by ring)
  refine subtract E h₂ i (opposite_bounded ha.bounded _ _ _) he.bound ?_
  exact (E.exchange _ hr hR ha ha' i).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Count
