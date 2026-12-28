module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Rim

/-! Pull a continuous plane reading through the square and rim
coordinates while retaining the exterior density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Split

open Cross.Plane (State)

variable (S : Mask h)

def trial (h : ℕ) : Observable →L[ℝ] State :=
  project0.comp (ContinuousLinearMap.mul ℝ Observable (weight h))

def paste : C(Base S × Config (Core S),SpinConfiguration 2) :=
  ⟨fun p => fillRegion (square h) p.1.1 ((separate S).symm (p.1.2,p.2)),
    (continuous_fillRegion (square h)).comp (continuous_fst.fst.prodMk
      ((separate S).symm.continuous.comp (continuous_fst.snd.prodMk continuous_snd)))⟩

def radial (F : Observable) : C(Base S,Test (Core S)) :=
  ContinuousMap.curry (F.comp (paste S))

theorem radial_add (F G : Observable) (p : Base S) :
    radial S (F+G) p = radial S F p + radial S G p := by ext; rfl

theorem radial_smul (c : ℝ) (F : Observable) (p : Base S) :
    radial S (c • F) p = c • radial S F p := by ext; rfl

theorem radial_mul (F G : Observable) (p : Base S) :
    radial S (F*G) p = radial S F p * radial S G p := by ext; rfl

theorem radial_norm (F : Observable) (p : Base S) : ‖radial S F p‖ ≤ ‖F‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x => F.norm_coe_le_norm (paste S (p,x))

def density : C(Base S,ℝ) :=
  ⟨fun p => Real.sqrt (weight h p.1),(weight h).continuous.sqrt.comp continuous_fst⟩

def raw : Observable →ₗ[ℝ] C(Base S,Space S) where
  toFun F := ⟨fun p => density S p • lift (radial S F p),
    (density S).continuous.smul (lift.continuous.comp (radial S F).continuous)⟩
  map_add' F G := by
    refine ContinuousMap.ext fun p => ?_
    simp only [ContinuousMap.coe_mk,ContinuousMap.add_apply,radial_add,map_add,smul_add]
  map_smul' c F := by
    refine ContinuousMap.ext fun p => ?_
    simp only [ContinuousMap.coe_mk,ContinuousMap.smul_apply,RingHom.id_apply,radial_smul,map_smul]
    exact smul_comm _ _ _

theorem raw_norm (F : Observable) :
    ‖raw S F‖ ≤ ‖density S‖ * ‖lift (I := Core S) (N := 2)‖ * ‖F‖ := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun p => ?_
  change ‖density S p • lift (radial S F p)‖ ≤ _
  rw [norm_smul,mul_assoc]
  exact mul_le_mul ((density S).norm_coe_le_norm p)
    ((lift.le_opNorm _).trans (mul_le_mul_of_nonneg_left (radial_norm S F p)
      (norm_nonneg _))) (norm_nonneg _) (norm_nonneg _)

def profile : Observable →L[ℝ] Field S :=
  (ContinuousMap.toLp 2 (law S) ℝ).comp ((raw S).mkContinuous _ (raw_norm S))

theorem profile_ae (F : Observable) :
    ⇑(profile S F) =ᵐ[law S] fun p => density S p • lift (radial S F p) :=
  ContinuousMap.coeFn_toLp _ _

end Split

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
