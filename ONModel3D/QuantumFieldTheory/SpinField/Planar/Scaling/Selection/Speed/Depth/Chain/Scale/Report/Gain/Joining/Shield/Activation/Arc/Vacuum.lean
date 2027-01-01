module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Decoupled.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Series

/-! The physical empty value and its derivatives determine the entire uncharged signal. No bound depends on the cardinality of a second chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc

open Network Network.Flow Finset Filter
open Scaling.Selection.Letter.Period.Magnetic (N)
open Residue (Expands coeffApply)
open scoped Classical Topology

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ a : Wide} {B t : ℝ} {X : Finset Site} {D : Record F W η θ B X}
    {T : Wide → ℝ → Table.Map W}

open Real (exp)

variable {R : Reading W} {w : W}

theorem Motion.vacuum (h : Motion D T t) (hr : D.Velocity R)
    (ha : η.val ≤ a.val) (hb : a.val ≤ θ.val) (he : R a 0 = T a t) (w : W) :
    Expands (fun z => exp a.val * T a (t+z) w)
      (fun k => N.eval W (Record.vacuum a w) (R a k)) := by
  have hf := ((expands (h.analytic a ha hb)).map (N.eval W (Record.vacuum a w)))
  change Expands (fun z => N.eval W (Record.vacuum a w) (T a (t+z)))
    (fun k => N.eval W (Record.vacuum a w) (coeff t (T a) k)) at hf
  simpa only [h.identify hr ha hb he,Record.vacuum,map_smul,
    _root_.smul_apply,N.eval_dirac,smul_eq_mul] using hf

theorem Motion.unit (h : Motion D T t) (hr : D.Velocity R)
    (ha : η.val ≤ a.val) (hb : a.val ≤ θ.val) (he : R a 0 = T a t)
    (hw : ∀ᶠ z : ℝ in 𝓝 0, exp a.val * T a (t+z) w = 1) (s : ℝ) :
    series R a (Record.vacuum a w) s = 1 := by
  have hc : Expands (fun _ : ℝ => (1:ℝ)) (fun i => if i = 0 then 1 else 0) := by
    refine .of_forall fun z => (hasSum_ite_eq (0:ℕ) (1:ℝ)).congr_fun fun i => ?_
    by_cases hi : i = 0 <;> simp [hi]
  have hh := (h.vacuum hr ha hb he w).unique hc hw
  have hv (k : ℕ) : N.eval W (Record.vacuum a w) (R a k) = if k = 0 then 1 else 0 :=
    congrFun hh k
  rw [series,tsum_eq_single 0]
  · simp [hv]
  intro k hk
  simp [hv,hk]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc
end
