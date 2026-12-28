module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Rim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Onto
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Action

/-! A bounded interior operator controlled by the rim acts trivially
on the true exterior. Its pullback is exactly the local square action. -/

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
open ContinuousLinearMap (adjoint adjoint_inner_left)

variable {S : Mask h}

abbrev Operator (S : Mask h) := Fiberwise (prior (Rim S)) (Space S)

def enlarge (Y : Operator S) : Fiberwise (law S) (Space S) where
  op p := Y.op p.2
  measurable := Y.measurable.comp_measurePreserving measurePreserving_snd
  bound p := Y.bound p.2

def inside (Y : Operator S) : Square.Map h :=
  (isometry S).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (Y.operator.comp (split S).toContinuousLinearMap)

theorem split_inside (Y : Operator S) (x : Square.Space h) :
    split S (inside Y x) = Y.operator (split S x) :=
  (isometry S).apply_symm_apply (Y.operator (split S x))

theorem packet_operator (Y : Operator S) (U : Exterior h) (x : Square.Space h) :
    (enlarge Y).operator (packet S U x) = packet S U (inside Y x) := by
  apply Lp.ext
  have hm : MeasurePreserving Prod.snd (law S) (prior (Rim S)) := measurePreserving_snd
  have ht := hm.quasiMeasurePreserving.ae (Y.operator_ae (split S x))
  filter_upwards [(enlarge Y).operator_ae (packet S U x),packet_ae S U x,
    packet_ae S U (inside Y x),ht] with p hy hx he ht
  change Y.operator (split S x) p.2 = Y.op p.2 (split S x p.2) at ht
  rw [hy,hx,he,split_inside,ht,map_smul]
  rfl

theorem intertwine (hh : 1 ≤ h) (Y : Operator S) (v : State) :
    (enlarge Y).operator (rim S hh v) = rim S hh ((extension hh).act (inside Y) v) := by
  let R := (rim S hh).toContinuousLinearMap
  refine on_products hh (A := (enlarge Y).operator.comp R)
    (B := R.comp ((extension hh).act (inside Y))) ?_ v
  intro U x
  change (enlarge Y).operator (rim S hh (attach U x)) =
    rim S hh ((extension hh).act (inside Y) (attach U x))
  rw [intertwines hh U,rim_attach,rim_attach,packet_operator]

theorem pull (hh : 1 ≤ h) (Y : Operator S) :
    (enlarge Y).pull (rim S hh) = (extension hh).act (inside Y) := by
  refine ContinuousLinearMap.ext fun v => ext_inner_right ℝ fun w => ?_
  change ⟪adjoint (rim S hh).toContinuousLinearMap
    ((enlarge Y).operator (rim S hh v)),w⟫_ℝ = _
  rw [adjoint_inner_left,intertwine]
  exact (rim S hh).inner_map_map _ _

theorem local_pull (hh : 1 ≤ h) (Y : Operator S) :
    (extension hh).Local ((enlarge Y).pull (rim S hh)) := by
  rw [pull]
  exact (extension hh).local_act _

theorem pull_ae (hh : 1 ≤ h) (Y : Operator S) (v : State) :
    ∀ᵐ p ∂law S, rim S hh ((extension hh).act (inside Y) v) p =
      Y.op p.2 (rim S hh v p) := by
  rw [← intertwine]
  exact (enlarge Y).operator_ae _

end Split

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
