module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Axis

/-! Lowering in a direction fixed by a half-turn preserves its odd
character. At the threshold the result also lies on the invariant
real magnetic line, so it vanishes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg

open Critical Critical.Interaction Filter MeasureTheory Stress
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Insertion.Radial
open Stress.Fusion.Odd
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ d t : ℝ} {x y : Magnetic K Δ} {i j k : Fin 3}

private theorem axial_turn {G : ScalarStressKernel 2 (Fin 2)} {x y : Space G Δ}
    (hc : G.IsConformal (fun _ => Δ)) (hy : Lowers k x y)
    (hij : i ≠ j) (hi : i ≠ k) (hj : j ≠ k) (ht : turn G Δ i j t x = -x) :
    turn G Δ i j t y = -y := by
  have ha : (planeFrame i j (-t)).mulVec (axis k) = axis k := by
    rw [plane_mulVec]
    simp [plane,axis,Pi.single_eq_of_ne hi,Pi.single_eq_of_ne hj]
  apply inner_vector_ext
  intro a
  rw [inner_neg_left,hy.vector,← inner_neg_left,← ht,turn_adjoint hc hij,turn_adjoint hc hij,
    vector_eq_state,turn,spatial_state hc (plane_orthogonal hij (-t)) a.label a.good,
    Word.P,spatial_translate hc (plane_orthogonal hij (-t)) a.label a.good,ha]
  let b := (a.good.spatial (plane_orthogonal hij (-t))).word a.label
  have hh := hy.vector b
  rw [vector_eq_state] at hh
  exact hh

variable (h : Geometry K Δ) (hs : realSpan K Δ ≤ sector Δ (Magnet.state K Δ 0))
include h hs

theorem away (hx : x ∈ axial K Δ i) (he : Eigen (magneticExtension K) Δ d x)
    (hd : d ≤ Δ + 1) (hi : i ≠ k) : Lowers k x 0 := by
  obtain ⟨c,hc⟩ := lowering_scalar h hs hx.1 he hd k
  obtain ⟨a,b,hab,hi',ha,hb⟩ := perpendicular hi
  have hh := axial_turn h.conformal hc hab.ne ha hb (hx.2 a b hab hi')
  rw [map_smul,turn_fixed h hs hab.ne] at hh
  have hz : (2 : ℝ) • (c • Magnet.state K Δ 0) = 0 := by
    rw [two_smul,← sub_neg_eq_add,← hh,sub_self]
  rwa [(smul_eq_zero.mp hz).resolve_left (by norm_num)] at hc

theorem axial_lower (hx : x ∈ axial K Δ i) (he : Eigen (magneticExtension K) Δ d x)
    (hd : d ≤ Δ + 1) :
    ∃ c : ℝ, ∀ k : Fin 3, Lowers k x ((if i = k then c else 0) • Magnet.state K Δ 0) := by
  obtain ⟨c,hc⟩ := lowering_scalar h hs hx.1 he hd i
  refine ⟨c,fun k => ?_⟩
  split
  next hki => exact hki ▸ hc
  next hki =>
    rw [zero_smul]
    exact away h hs hx he hd hki

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg
end
