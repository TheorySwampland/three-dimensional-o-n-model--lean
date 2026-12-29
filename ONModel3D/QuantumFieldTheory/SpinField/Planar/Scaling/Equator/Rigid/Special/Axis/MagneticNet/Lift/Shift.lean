module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Physical
import Mathlib.Tactic.FinCases

/-! The magnetic embedding respects physical planar translations. The
even shifts used in the physical clock act on the very same lattice
representatives as the conditional expectation defining the embedding. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet

open Critical Filter MeasureTheory NonGaussian
open Equator.Loop.Time
open Equator.Plane (place)
open Equator.Plane.Bridge (place_zero)
open Light.Plane (nested_le toWhole)
open Recovery.Plane (Realization space face_le)
open Recovery.Plane.Embedding
open Recovery.Plane.Cone (spatial spatial_pull)
open Recovery.Plane.Cone.Position
open Recovery.Plane.Cone.Physical (translation_plane embed_shift)
open QFTInfra.Foundation (Point)
open scoped Topology

private theorem offset_limit {a : ℕ → Spacing} {t : ℕ → ℝ}
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹) (y : ℂ) :
    Tendsto (fun n => Recovery.location (a n) (place (offset t y n))) atTop
      (𝓝 (![0,y.re,y.im] : Point 2)) := by
  refine (tendsto_iff_ultrafilter _ _ _).mpr fun U hu => tendsto_pi_nhds.mpr fun i => ?_
  have h (j : Fin 2) : Tendsto (fun n => (a n).val * (offset t y n j : ℝ)) U
      (𝓝 (if j = 0 then y.re else y.im)) := by
    refine (halfSteps_limit (U := U) (ht.mono_left hu) y j).congr' (Eventually.of_forall fun n => ?_)
    dsimp only
    rw [he,offset,two_nsmul,Pi.add_apply,Pi.add_apply,Int.cast_add,
      ← two_mul,div_eq_mul_inv,mul_comm]
  fin_cases i
  · change Tendsto (fun n => (a n).val * ((0 : ℤ) : ℝ)) U (𝓝 (0 : ℝ))
    simp
  · exact h 0
  · exact h 1

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {Q : FieldLaw 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Recovery.Strong.Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

theorem j_whole (x : space Q) :
    toWhole hν hW (ht.mono_left hu) (j r hν hS ha hl hn hu (nested_le U hW) ht he x) =
      Light.Ultra.vector U (lattice r x) := by
  apply (Light.Plane.embed hν (nested_le U hW)).injective
  rw [Light.Plane.embed_toWhole,j_realize]
  rfl

theorem j_shift (y : ℂ) (x : space Q) :
    (Recovery.Plane.Cone.Physical.translation hν hW (ht.mono_left hu)).op
      (UniqueCFT.Geometry.Pulse.plane y) (j r hν hS ha hl hn hu (nested_le U hW) ht he x) =
    j r hν hS ha hl hn hu (nested_le U hW) ht he (translation hν hS ha hl ![0,y.re,y.im] x) := by
  apply (toWhole hν hW (ht.mono_left hu)).injective
  rw [translation_plane,embed_shift,j_whole,j_whole,displacement,motion_vector]
  apply sub_eq_zero.mp
  rw [← map_sub,← norm_eq_zero]
  refine tendsto_nhds_unique (Light.Ultra.norm_vector U _) ?_
  have ha₁ := lift_shift r hν hS ha hl hn (offset_limit ht he y) x
  have ha₂ := lattice_limit r hν hS ha hl hn (translation hν hS ha hl ![0,y.re,y.im] x)
  have hd := (ha₁.sub ha₂).norm
  rw [sub_self,norm_zero] at hd
  refine (hd.mono_left hu).congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [← map_sub,LinearIsometry.norm_map,← spatial_pull hν _ (place_zero _),
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet
