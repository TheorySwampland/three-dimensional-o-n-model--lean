module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Wave.Prefix

/-! The old gradient is evaluated at the center of the parent cell.
Its norm varies continuously with the coefficients already read,
independently of the choices at the unused scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Wave

open Budget

variable (ω : ℕ → Coeff) (θ δ : ℝ) (k₀ k : ℕ)

theorem differentiable_block (v n : ℕ) : Differentiable ℝ (block ω θ v n) := by
  induction n generalizing v with
  | zero => exact differentiable_id
  | succ n ih =>
    exact (differentiable_phi (ω v) θ (by positivity : 0 < (2:ℝ)^v)).comp (ih (v-1))

theorem fderiv_block_succ (v n : ℕ) (x : Space) :
    fderiv ℝ (block ω θ v (n+1)) x =
      (fderiv ℝ (phi (ω v) θ (2^v)) (block ω θ (v-1) n x)).comp
        (fderiv ℝ (block ω θ (v-1) n) x) :=
  fderiv_comp x ((differentiable_phi _ θ (by positivity : 0 < (2:ℝ)^v)) _)
    (differentiable_block ω θ _ _ x)

theorem continuous_fderiv_block (v n : ℕ) :
    Continuous fun p : (ℕ → Coeff) × Space => fderiv ℝ (block p.1 θ v n) p.2 := by
  induction n generalizing v with
  | zero =>
    change Continuous fun p : (ℕ → Coeff) × Space => fderiv ℝ id p.2
    simp only [fderiv_id]
    exact continuous_const
  | succ n ih =>
    simp only [fderiv_block_succ]
    exact ((continuous_fderiv_phi θ (by positivity : 0 < (2:ℝ)^v)).comp
      (((continuous_apply v).comp continuous_fst).prodMk
        (continuous_block θ (v-1) n))).clm_comp (ih (v-1))

theorem differentiable_compose (L : List Segment) :
    Differentiable ℝ (compose ω δ k₀ k L) := by
  induction L with
  | nil => exact differentiable_id
  | cons s L ih =>
    exact (differentiable_block ω (amplitude δ k₀ k s) s.v (layers k s)).comp ih

theorem fderiv_compose_cons (s : Segment) (L : List Segment) (x : Space) :
    fderiv ℝ (compose ω δ k₀ k (s :: L)) x =
      (fderiv ℝ (block ω (amplitude δ k₀ k s) s.v (layers k s))
        (compose ω δ k₀ k L x)).comp (fderiv ℝ (compose ω δ k₀ k L) x) :=
  fderiv_comp x (differentiable_block ω _ _ _ _) (differentiable_compose ω δ k₀ k L x)

theorem continuous_fderiv_compose (L : List Segment) :
    Continuous fun p : (ℕ → Coeff) × Space => fderiv ℝ (compose p.1 δ k₀ k L) p.2 := by
  induction L with
  | nil =>
    change Continuous fun p : (ℕ → Coeff) × Space => fderiv ℝ id p.2
    simp only [fderiv_id]
    exact continuous_const
  | cons s L ih =>
    simp only [fderiv_compose_cons]
    exact ((continuous_fderiv_block (amplitude δ k₀ k s) s.v (layers k s)).comp
      (continuous_fst.prodMk (continuous_compose δ k₀ k L))).clm_comp ih

theorem fderiv_height (L : List Segment) (x : Space) :
    fderiv ℝ (height ω δ k₀ k L) x =
      (EuclideanSpace.proj 0).comp (fderiv ℝ (compose ω δ k₀ k L) x) :=
  ((EuclideanSpace.proj 0 : Space →L[ℝ] ℝ).hasFDerivAt.comp x
    (differentiable_compose ω δ k₀ k L x).hasFDerivAt).fderiv

theorem continuous_fderiv_height (L : List Segment) :
    Continuous fun p : (ℕ → Coeff) × Space => fderiv ℝ (height p.1 δ k₀ k L) p.2 := by
  simp only [fderiv_height]
  exact continuous_const.clm_comp (continuous_fderiv_compose δ k₀ k L)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Wave
end
