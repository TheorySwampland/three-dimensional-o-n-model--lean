module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Fiber

/-! Use the product of the original Gibbs measure and the Haar rim
measure to retain the exterior of the square in the direct integral. -/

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

abbrev Base := SpinConfiguration 2 × Outer S
abbrev law := vacuum.prod (prior (Rim S))
abbrev Field := Lp (Space S) 2 (law S)

theorem square_packet (U : Exterior h) (x : Square.Space h) :
    MemLp (fun p : Base S => coefficient U p.1 • split S x p.2) 2 (law S) := by
  have ha := (coefficient U).continuous.memLp_top_of_hasCompactSupport (.of_compactSpace _) vacuum
  exact (ha.comp_measurePreserving (measurePreserving_fst (ν := prior (Rim S)))).smul
    ((Lp.memLp (split S x)).comp_measurePreserving measurePreserving_snd)

def packet (U : Exterior h) (x : Square.Space h) : Field S :=
  (square_packet S U x).toLp _

theorem packet_ae (U : Exterior h) (x : Square.Space h) :
    ⇑(packet S U x) =ᵐ[law S] fun p => coefficient U p.1 • split S x p.2 :=
  (square_packet S U x).coeFn_toLp

theorem packet_inner (U V : Exterior h) (x y : Square.Space h) :
    ⟪packet S U x,packet S V y⟫_ℝ = ⟪x,y⟫_ℝ * coupling U V := by
  rw [L2.inner_def,mul_comm,← (split S).inner_map_map x y,L2.inner_def,coupling,
    ← integral_prod_mul]
  refine integral_congr_ae ?_
  filter_upwards [packet_ae S U x,packet_ae S V y] with p hx hy
  rw [hx,hy,real_inner_smul_left,real_inner_smul_right]
  simp only [coefficient,ContinuousMap.coe_mk,ContinuousMap.mul_apply]
  linear_combination
    (U.val p.1 * V.val p.1 * ⟪split S x p.2,split S y p.2⟫_ℝ) * Real.sq_sqrt (weight_pos h p.1).le

theorem exists_rim (hh : 1 ≤ h) :
    ∃ R : State →ₗᵢ[ℝ] Field S, ∀ U : Exterior h, ∀ x, R (attach U x) = packet S U x := by
  obtain ⟨R,hR⟩ := transport (fun i : Exterior h × Square.Space h => attach i.1 i.2)
    (fun i => packet S i.1 i.2) (products_total hh)
    (fun i j => (packet_inner S _ _ _ _).trans (attach_inner hh _ _ _ _).symm)
  exact ⟨R,fun U x => hR (U,x)⟩

def rim (hh : 1 ≤ h) : State →ₗᵢ[ℝ] Field S := (exists_rim S hh).choose

theorem rim_attach (hh : 1 ≤ h) (U : Exterior h) (x : Square.Space h) :
    rim S hh (attach U x) = packet S U x :=
  (exists_rim S hh).choose_spec U x

theorem base_ae (hh : 1 ≤ h) (f : Test (Patch h)) :
    ⇑(rim S hh ((extension hh).base (lift f))) =ᵐ[law S]
      fun p => coefficient (anchor h) p.1 • lift (slice S f p.2) := by
  change ⇑(rim S hh ((extension hh).base.toContinuousLinearMap (lift f))) =ᵐ[law S] _
  rw [extension_base,rim_attach]
  refine (packet_ae S _ _).trans ?_
  have hm : MeasurePreserving Prod.snd (law S) (prior (Rim S)) := measurePreserving_snd
  exact (hm.quasiMeasurePreserving.ae (split_lift_ae S f)).mono fun p hp =>
    congrArg (coefficient (anchor h) p.1 • ·) hp

end Split

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
