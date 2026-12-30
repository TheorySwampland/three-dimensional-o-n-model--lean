module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Gradient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Symmetry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Basic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Triangle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The zero-field axial product of two translated scalar insertions
fixes the coefficient of the sixth-power vacuum singularity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source

open Filter MeasureTheory StatisticalMechanics Stress.Fixed Peak.Wall.Width
open Stress (direction)
open Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Displacement (inBox_bounded)
open NonGaussian (betaChi)
open QFTInfra.Lattice.MaximalCorrelation (axisReflection signedPermutation)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Thermal.Exclusion.Detection.Mixing (borel_norm)
open Selection.Threshold (Fiber)
open Thermal.Exclusion.Detection.Positive.Cross (Frame)
open Thermal.Exclusion.Delete.Exterior (radius_limit time_order)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open scoped Topology

variable {ν : Grid.Law}

def axialProduct (ν : Grid.Law) (X : Observable) (q : ℕ) :=
  ∫ σ, X σ * shift (Pi.single 2 (2 * (q : ℤ))) X σ ∂ν.toMeasure

theorem axialProduct_eq (hν : IsFreeBoundaryState betaChi ν)
    {X : Observable} (h : WallFilter.Scalar X) (hb : IsBoundedObservable X)
    {r q : ℕ} (hs : DependsOn X (box r : Set Site)) (hr : r ≤ q) :
    axialProduct ν X q = Shell.mirror ν X q ^ 2 := by
  rw [Shell.mirror_sq hν hb.1 (inBox_bounded ν hb hs).memLp hs hr]
  refine integral_congr_ae (Eventually.of_forall fun σ => congrArg (X σ * ·) ?_)
  let z : Site := Pi.single 2 (2 * (q : ℤ))
  let τ := QFTInfra.LatticeMaximalCorrelation.translate z σ
  let a : Fin 3 → Bool := fun j => decide (j ≠ 2)
  have he : σ ∘ axisReflection 2 (2 * (q : ℤ)) =
      τ ∘ signedPermutation (Equiv.refl _) (direction ∘ a) := by
    funext x
    refine congrArg σ (funext fun j => ?_)
    by_cases hj : j = 2
    · subst j
      simp [axisReflection, signedPermutation, direction, a, z, sub_eq_add_neg]
    · simp [axisReflection, signedPermutation, direction, a, z, hj]
  change X τ = X (σ ∘ axisReflection 2 (2 * (q : ℤ)))
  rw [he, h.cubic]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {P : Fiber} {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {j : P.E → H} {U : H}
    {ι : Type*} {u : Ultrafilter ι} {N q : ι → ℕ}
    {C : Frame P (u : Filter ι)} {X : ι → Observable} {t : ℝ}

theorem Label.axial_product (h : Label C N j J l p X 3 U) (hj : ∀ x, ‖j x‖ = ‖x‖)
    (hν : IsFreeBoundaryState betaChi ν) (hn : Tendsto N u atTop)
    (hX : PowerPrice u N X 3) (hs : ∀ᶠ i in u, WallFilter.Scalar (X i)) (ht : 0 < t)
    (hq : Tendsto (fun i => (q i : ℝ) / N i) u (𝓝 t)) :
    Tendsto (fun i => axialProduct ν (X i) (q i)) u
      (𝓝 ((8 * ‖output J l p 1 U‖) ^ 2 / (2 * t) ^ 6)) := by
  obtain ⟨_, _, hp⟩ := hX
  have hm := ((h.read t ht).norm hj hq).pow 2
  rw [output_power_norm ht, show ((t ^ 3)⁻¹ * ‖output J l p 1 U‖) ^ 2 =
    (8 * ‖output J l p 1 U‖) ^ 2 / (2 * t) ^ 6 by field_simp; ring] at hm
  refine hm.congr' ?_
  filter_upwards [hs, hp _ (half_pos ht),
    (time_order hn (radius_limit hn (half_pos ht)) hq (half_lt_self ht)).1] with i hi hx hr
  rw [axialProduct_eq hν hi hx.1 hx.2.1 hr.le, borel_norm hx.1 hx.2.1 hr.le,
    free_unique hν NonGaussian.Threshold.free_at_chi]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source
end
