module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Insert.Tensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole.Frame

/-! Prepare one magnetic leg from the neutral tensors with one
half-step on each side of the insertion. Reflection allows its
pairing with a point state to be evaluated on the two-point word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Insert

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open Stress.Insertion.Radial hiding step shrink
open Stress.Insertion.Radial.Buffer
open Stress.Geometry
open NonGaussian.Pairing
open Crossing (Spectrum)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Q : FieldLaw 2} {μ : Spectrum} {Δ : ℝ} {z : Point 2}

def site (i : Fin 3) : Point 2 := (1/2:ℝ) • axis i

theorem site_radius (i : Fin 3) : radius (site i) = 1/2 := by
  rw [site,radius_smul (by norm_num : (0:ℝ) ≤ 1/2)]
  simp [axis,radius,Pi.single_apply]

theorem site_ne (i : Fin 3) : site i ≠ 0 := z_ne (site_radius i)

theorem site_inside (i : Fin 3) : radius (site i) < 1 := by rw [site_radius]; norm_num

def unit (Δ d : ℝ) : ℝ := (1/2:ℝ)^Δ * shrink^Δ * (1/2:ℝ)^(d-2*Δ)

theorem unit_pos (Δ d : ℝ) : 0 < unit Δ d := by
  unfold unit shrink
  positivity

def prepare (K : Kernel 2) (Δ d : ℝ) (i : Fin 3) (x : Magnetic K Δ) :=
  (unit Δ d)⁻¹ • action K Δ (site_radius i) x

variable (r : Bond.Radial Q Δ μ) (h : Geometry r.K Δ) (hw : WordBound Q)
    (i : Fin 3) (d : ℝ)
include h hw

theorem real {x : Magnetic r.K Δ} (hx : x ∈ neutral r.K Δ) :
    prepare r.K Δ d i x ∈ realSpan r.K Δ := by
  refine Submodule.smul_mem _ _ ?_
  let A := action r.K Δ (site_radius i)
  suffices hs : neutral r.K Δ ≤ (realSpan r.K Δ).comap A.toLinearMap from hs hx
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
    ((Submodule.isClosed_topologicalClosure _).preimage A.continuous)
  rintro _ ⟨a,rfl⟩
  change A (contracted r.K Δ a) ∈ realSpan r.K Δ
  rw [contracted,map_sum]
  refine Submodule.sum_mem _ fun l _ => ?_
  by_cases hl : a.c l = 0
  · rw [hl,zero_smul,map_zero]
    exact Submodule.zero_mem _
  unfold A
  rw [map_smul,action_word r h hw]
  refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
  exact Submodule.le_topologicalClosure _
    (Submodule.subset_span ⟨⟨_,real_step a hl (site_radius i)⟩,rfl⟩)

theorem single (x : Magnetic r.K Δ) {y : Point 2} (hy : y ≠ 0) (hy' : radius y < 1) :
    ⟪prepare r.K Δ d i x,pole r.K Δ y⟫_ℝ =
      (unit Δ d)⁻¹ * ((1/2:ℝ)^Δ * shrink^Δ *
        ⟪x,state (magneticExtension r.K) Δ ![0,0] ![site i,shrink • y]⟫_ℝ) := by
  let a := Stress.Fusion.Odd.Layer.one y hy hy' 0
  let b := step (site_radius i) 0 a
  have hl : b.label = ![0,0] := by funext j; fin_cases j <;> rfl
  have hp : b.point = ![site i,shrink • y] := by funext j; fin_cases j <;> rfl
  rw [prepare,real_inner_smul_left,← ContinuousLinearMap.adjoint_inner_right,
    self_adjoint r h hw,pole_word hy hy',action_word r h hw,real_inner_smul_right,
    Buffer.mass,site_radius,energy,show (Stress.Fusion.Odd.Layer.one y hy hy' 0).length = 1 from rfl,
    pow_one,vector_eq_state]
  erw [hl,hp]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Insert
end
