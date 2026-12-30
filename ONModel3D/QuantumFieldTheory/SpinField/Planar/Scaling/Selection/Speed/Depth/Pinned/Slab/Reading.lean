module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Slab.Lower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Slab.Average
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A family of slabs of the free state which is symmetric in the middle
plane and can be glued up to errors bounded in mean square. Every average
over positions in a range comparable to the thickness has covariances
bounded below at all shifts along the axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Slab

open MeasureTheory StatisticalMechanics NonGaussian
open Stress.Fixed.Construction.Mesh.Rotation.Spectrum
open scoped InnerProductSpace ENNReal
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {t : Fin 3} {X Y : C(Ω,ℝ)}

/-- The mean square class of a continuous reading. -/
def cls (ν : ProbabilityMeasure Ω) : C(Ω,ℝ) →L[ℝ] Lp ℝ 2 ν.toMeasure := ContinuousMap.toLp 2 ν.toMeasure ℝ

theorem cls_ae (ν : ProbabilityMeasure Ω) (X : C(Ω,ℝ)) : cls ν X =ᵐ[ν.toMeasure] X := ContinuousMap.coeFn_toLp _ _

theorem inner_cls (ν : ProbabilityMeasure Ω) (X Y : C(Ω,ℝ)) :
    ⟪cls ν X,cls ν Y⟫_ℝ = ∫ σ, X σ * Y σ ∂ν.toMeasure := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [cls_ae ν X,cls_ae ν Y] with σ h₁ h₂
  rw [h₁,h₂]
  exact mul_comm _ _

theorem norm_cls (ν : ProbabilityMeasure Ω) (X : C(Ω,ℝ)) : ‖cls ν X‖ = size ν X := by
  rw [size,← Real.sqrt_sq (norm_nonneg (cls ν X)),← real_inner_self_eq_norm_sq,inner_cls]
  simp only [sq]

theorem preserving (hν : IsFreeBoundaryState betaChi ν) (a : Site) :
    MeasurePreserving (move a) ν.toMeasure ν.toMeasure := (Threshold.state_of_free hν).stationary a

/-- Time shifts on mean square classes. -/
def evolve (hν : IsFreeBoundaryState betaChi ν) (t : Fin 3) (n : ℤ) :
    Lp ℝ 2 ν.toMeasure →ₗᵢ[ℝ] Lp ℝ 2 ν.toMeasure :=
  Lp.compMeasurePreservingₗᵢ ℝ (move (along t n)) (preserving hν _)

theorem evolve_cls (hν : IsFreeBoundaryState betaChi ν) (n : ℤ) (X : C(Ω,ℝ)) :
    evolve hν t n (cls ν X) = cls ν (X.comp (move (along t n))) := by
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving (cls ν X) (preserving hν (along t n))).trans ?_
  refine ((preserving hν (along t n)).quasiMeasurePreserving.ae_eq_comp (cls_ae ν X)).trans ?_
  exact (cls_ae ν (X.comp (move (along t n)))).symm

theorem move_move (a b : Site) (σ : Ω) : move a (move b σ) = move (b+a) σ := by
  funext x
  exact congrArg σ (add_assoc b a x).symm

theorem evolve_zero (hν : IsFreeBoundaryState betaChi ν) (x : Lp ℝ 2 ν.toMeasure) : evolve hν t 0 x = x := by
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving x (preserving hν (along t 0))).trans (.of_forall fun σ => ?_)
  refine congrArg x (funext fun y => congrArg σ ?_)
  simp [along]

theorem evolve_add (hν : IsFreeBoundaryState betaChi ν) (m n : ℤ) (x : Lp ℝ 2 ν.toMeasure) :
    evolve hν t (m+n) x = evolve hν t m (evolve hν t n x) := by
  apply Lp.ext
  have h₁ := Lp.coeFn_compMeasurePreserving x (preserving hν (along t (m+n)))
  have h₂ := Lp.coeFn_compMeasurePreserving (evolve hν t n x) (preserving hν (along t m))
  have h₃ := (preserving hν (along t m)).quasiMeasurePreserving.ae_eq_comp
    (Lp.coeFn_compMeasurePreserving x (preserving hν (along t n)))
  refine h₁.trans (Filter.EventuallyEq.symm (h₂.trans (h₃.trans (.of_forall fun σ => ?_))))
  change x (move (along t n) (move (along t m) σ)) = x (move (along t (m+n)) σ)
  rw [move_move,along_add]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Slab
