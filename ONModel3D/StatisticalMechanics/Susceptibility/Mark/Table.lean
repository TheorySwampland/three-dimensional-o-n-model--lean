module

public import ONModel3D.StatisticalMechanics.Susceptibility.Mark.Background

/-! The two-table estimate and monotonicity in the four marked legs, including
coincident endpoints and overlapping profiles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Mark

open LeeYang
open FixedCenter.Large.Projection
open FixedCenter.Large.Radial (Positive)
open LayerBridge.Capacity (mean_const_mul)

variable {N : ℕ+} {V E : Type}

/-- Coefficientwise comparison of polynomials with nonnegative coefficients. -/
structure Below (p q : Poly V N) : Prop where
  lower : Positive p
  diff : Positive (q - p)

theorem Below.upper {p q : Poly V N} (h : Below p q) : Positive q := by
  simpa only [sub_add_cancel] using h.diff.add h.lower

theorem Below.mul {p q r s : Poly V N} (hp : Below p q) (hr : Below r s) :
    Below (p*r) (q*s) := by
  refine ⟨hp.lower.mul hr.lower, ?_⟩
  rw [show q*s - p*r = (q-p)*s + p*(s-r) by ring]
  exact (hp.diff.mul hr.upper).add (hp.lower.mul hr.diff)

variable [Fintype V] [Fintype E] [DecidableEq V]
  {D : ℝ} (A : Frame N V E D) {f P Q U W : V → ℝ} {l : Fin N}

omit [DecidableEq V] in
theorem leg_below (i : Fin N) (hp : 0 ≤ P) (hq : P ≤ Q) : Below (leg i P) (leg i Q) := by
  refine ⟨positive_leg _ hp, ?_⟩
  rw [← leg_sub]
  exact positive_leg _ (sub_nonneg.mpr hq)

/-- After both rotations the four legs have nonnegative coefficients separately. -/
theorem marked_mono (hl : Extra A l) (hf : 0 ≤ f)
    {P' Q' U' W' : V → ℝ} (hp : 0 ≤ P) (hq : 0 ≤ Q) (hu : 0 ≤ U) (hw : 0 ≤ W)
    (hp' : P ≤ P') (hq' : Q ≤ Q') (hu' : U ≤ U') (hw' : W ≤ W') :
    read A f (marked A.i A.j A.k P Q U W) ≤ read A f (marked A.i A.j A.k P' Q' U' W') := by
  rw [marked_eq A hl, marked_eq A hl, ← sub_nonneg, ← map_sub]
  have h1 := (leg_below A.j hu hu').mul (leg_below A.j hw hw')
  have h2 := (leg_below A.k hp hp').mul (leg_below A.k hf le_rfl)
  have h3 := (leg_below l hq hq').mul (leg_below l hf le_rfl)
  exact read_nonneg A hf (((h1.mul h2).mul h3).diff)

/-- The two-table form of anisotropy/null (1). -/
theorem table_le (hl : Extra A l) (hf : 0 ≤ f) (hp : 0 ≤ P) (hq : 0 ≤ Q) :
    read A f (marked A.i A.j A.k P Q P Q) ≤
      9/2 * read A f (leg A.j P * leg A.j Q) * read A f (leg A.i P) * read A f (leg A.i Q) := by
  rw [marked_eq A hl, ← to_field A f P, ← to_field A f Q]
  exact (extraGraph A hf hl).bound hp hq hf

/-- In expectation notation the two field profiles on the right are the axial
magnetizations, while the remaining factor is the transverse kernel. -/
theorem two_tables (hl : Extra A l) (hf : 0 ≤ f) (hp : 0 ≤ P) (hq : 0 ≤ Q) :
    let H := A.action f
    mean H (fun σ => (projection P A.i σ * projection Q A.i σ -
      projection P A.k σ * projection Q A.k σ) * (projection P A.j σ * projection Q A.j σ)) ∈
      Set.Icc 0 (9/2 * mean H (fun σ => projection P A.j σ * projection Q A.j σ) *
        mean H (projection P A.i) * mean H (projection Q A.i)) := by
  intro H
  have h : 0 ≤ read A f (marked A.i A.j A.k P Q P Q) := by
    rw [marked_eq A hl]
    exact read_nonneg A hf ((((positive_leg _ hp).mul (positive_leg _ hq)).mul
      ((positive_leg _ hp).mul (positive_leg _ hf))).mul ((positive_leg _ hq).mul (positive_leg _ hf)))
  have ht := table_le A hl hf hp hq
  simp only [read_apply, marked, funext (ev_mul _ _), funext (ev_sub _ _), funext (ev_leg _ _)] at h ht
  exact ⟨h,ht⟩

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Mark
end
