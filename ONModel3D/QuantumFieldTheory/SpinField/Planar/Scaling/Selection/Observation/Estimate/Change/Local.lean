module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Translate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.ShiftSum

/-! # The averaged tensor retains all symmetries and local bounds -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh (Local)
open Stress.Fixed.Construction.Mesh.Grid (Law Input Controlled)
open Stress (direction)
open Displacement
open QFTInfra.LatticeMaximalCorrelation renaming shift → move
open Stress.Fixed.Construction.Mesh.Grid (bounded_sq sq_average_le)
open Stress.Fixed.Construction.Mesh.Root (permuteCell sum_permuteCell permuteCell_add)
open QFTInfra.LatticeMaximalCorrelation renaming translate → moveSpin

variable {ν : Law} {U : Raw} {r : ℕ} {B D : ℝ}

theorem smooth_apply (l : ℕ) (U : Raw) (σ : SpinConfiguration 2) (i j : Fin 3) :
    smooth l U σ i j =
      ((box l).card : ℝ)⁻¹ * ∑ u ∈ box l, U (moveSpin u σ) i j :=
  average_apply _ _ _ _

theorem smooth_cubic (hU : CubicTensor U) (l : ℕ) : CubicTensor (smooth l U) := by
  intro σ π s i j
  let g : Construction.Mesh.Root.CubeAction := (π,s)
  let a := (direction (s (π.symm i)) : ℝ) * direction (s (π.symm j))
  have hf (u : Site) :
      U (moveSpin u (σ ∘ permuteCell g)) i j =
        a * U (moveSpin (permuteCell g u) σ) (π.symm i) (π.symm j) := by
    have he : moveSpin u (σ ∘ permuteCell g) = moveSpin (permuteCell g u) σ ∘ permuteCell g :=
      funext fun x => congrArg σ (permuteCell_add g u x)
    rw [he]
    exact hU _ π s i j
  rw [smooth_apply, smooth_apply]
  change _ * (∑ u ∈ box l, U (moveSpin u (σ ∘ permuteCell g)) i j) = _
  simp only [hf, ← Finset.mul_sum]
  rw [sum_permuteCell g l (fun v => U (moveSpin v σ) (π.symm i) (π.symm j))]
  exact mul_left_comm _ _ _

theorem smooth_symmetric (h : ∀ σ, (U σ).IsSymm) (l : ℕ) (σ : SpinConfiguration 2) :
    (smooth l U σ).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  rw [smooth_apply, smooth_apply]
  exact congrArg (_ * ·) (Finset.sum_congr rfl fun u _ => (h _).apply i j)

theorem smooth_trace (h : ∀ σ, (U σ).trace = 0) (l : ℕ) (σ : SpinConfiguration 2) :
    (smooth l U σ).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, smooth_apply, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have he (u : Site) : ∑ i, U (moveSpin u σ) i i = 0 := h _
  simp only [he, Finset.sum_const_zero, mul_zero]

theorem free_le {X : Observable} (h : Controlled ν r B X) {k : ℕ} (hk : r ≤ k) :
    (∫ σ, |X σ| ∂(freeCube k).toMeasure) ≤ B := by
  refine (sq_le_sq₀ (integral_nonneg fun _ => abs_nonneg _) h.nonneg).mp ?_
  have hs := sq_average_le (h.bounded.abs.integrable (freeCube k))
    ((bounded_sq h.bounded.abs).integrable _)
  simp only [sq_abs] at hs
  exact hs.trans (h.moment _ (Or.inr ⟨k,hk,rfl⟩))

theorem Translates.smooth_local (h : Translates ν U r B) (hu : Local ν U r D) (l : ℕ) :
    Local ν (smooth l U) (r+l) B := by
  refine ⟨smooth_cubic hu.cubic l, smooth_trace hu.traceless l,
    fun i j => (h.average l i j).bounded.1, fun i j => (h.average l i j).support, ?_, ?_, ?_⟩
  · intro O σ τ he
    have hf (v : Site) : U (moveSpin v τ) = U (moveSpin v σ) :=
      hu.invariant O _ _ (fun u => he (v+u))
    exact Matrix.ext fun i j => by simp only [smooth_apply,hf]
  · intro k hk i j
    exact ⟨(h.average l i j).bounded.integrable _, free_le (h.average l i j) hk⟩
  · intro i j
    have ha := h.average l i j
    exact ⟨ha.inBox.memLp, Real.sqrt_le_iff.mpr ⟨ha.nonneg, ha.moment _ (Or.inl rfl)⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change
end
