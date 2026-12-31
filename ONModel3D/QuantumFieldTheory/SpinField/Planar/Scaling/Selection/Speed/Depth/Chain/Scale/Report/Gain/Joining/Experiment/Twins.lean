module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Cell

/-! The same local frame change relates two complete restart trees. Only
the finest sensor probabilities and the original channel are compared. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset MeasureTheory Reference
open Recovery.Letter (Sensor Word)
open Recovery.Layer.Band.Tree (child combine iterate iterate_read push)
open UniqueCFT.Report (Law)
open StatisticalMechanics
open LayerBridge.Exterior (read)
open scoped Classical

variable {B : Type} [Fintype B] [Nonempty B]
    {m i k ℓ : ℕ} {L R : Layout m} {H : Word B m → Law B}
    {r : Rows L B} {v : Rows R B} {z : Site} {P : Sensor B 0 ℓ}

open Recovery.Letter.Restart.Symmetry (Group3 digit site)
open Carrier.Spin (turn)
open StatisticalMechanics

variable {β : Group3 →* Equiv.Perm B} {a : Group3}
    {η ξ : Pattern 2 R.region}

omit [Nonempty B] in
private theorem push_mass (hH : Calibration.Equivariant β (fun w => (H w).mass))
    (P Q : ↥(box m) → Law B)
    (h : ∀ d y, (Q d).mass ((β a).symm y) = (P (digit a.1 m d)).mass y) (y : B) :
    ((Law.array Q).bind H).mass ((β a).symm y) = ((Law.array P).bind H).mass y := by
  rw [Law.bind_mass,Law.bind_mass]
  symm
  let e := Equiv.arrowCongr (digit a.1 m).symm (β a).symm
  refine Fintype.sum_equiv e _ _ fun w => congrArg₂ (· * ·) ?_ (hH a w y).symm
  symm
  refine Fintype.prod_equiv (digit a.1 m) _ _ fun d => ?_
  exact h d (w (digit a.1 m d))

inductive Twins (v : Rows R B) (H : Word B m → Law B) (β : Group3 →* Equiv.Perm B)
    (a : Group3) (η ξ : Pattern 2 R.region) : ℕ → Site → Site → Prop
  | leaf {z w : Site} (hz : z ∈ R.leaf) (hw : w ∈ R.leaf)
      (hs : ∀ d y, (v.sensor ⟨w,hw⟩ d ξ).mass ((β a).symm y) =
        (v.sensor ⟨z,hz⟩ (digit a.1 m d) η).mass y) : Twins v H β a η ξ 0 z w
  | parent {i : ℕ} {z w : Site} (hz : v.rule i z = H) (hw : v.rule i w = H)
      (hs : ∀ d, Twins v H β a η ξ i (R.down i z (digit a.1 m d)) (R.down i w d)) :
      Twins v H β a η ξ (i+1) z w

theorem Twins.mass (hH : Calibration.Equivariant β (fun w => (H w).mass))
    {w : Site} (h : Twins v H β a η ξ k z w) (y : B) :
    (v.output H ξ k w).mass ((β a).symm y) = (v.output H η k z).mass y := by
  induction h generalizing y with
  | leaf hz hw hs =>
    rw [Rows.output,Rows.output,Rows.start,Rows.start,dite_eq_left hz,dite_eq_left hw]
    exact push_mass hH _ _ hs y
  | parent hz hw _ ih =>
    rw [Rows.output,Rows.output,hz,hw]
    exact push_mass hH _ _ ih y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
