module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Window.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Agreement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Unpriced

/-! Collapse a prefix in both copies. Restoration of the upper rules
commutes with this collapse because all rules strictly below the
price layer are already the original ones. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open MeasureTheory StatisticalMechanics NonGaussian Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)

namespace Physical

variable {B U : Type} [Fintype B] [Fintype U] {m : ℕ}
    [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U}
    {L : Experiment.Layout m}
    {A P S : Finset L.Index} {r r' : Experiment.Rows L B}
    {t : Balance.Track B ρ J b G}

open Experiment (PricesAt)
open Real (exp)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Z : Finset Site}
    {k : ℕ} {p : PricesAt B m Z} {D : Finset ↥Z} {χ δ C : ℝ}
    {hν : IsFreeBoundaryState betaChi ν}

attribute [local instance 2000] indexDecidable stopDecidable
attribute [local instance] initialProbability priceProbability

open LayerBridge.Exterior (read)

namespace Window

variable {R : Experiment.Layout m} {j n : ℕ}
    {v v' : Experiment.Rows R B} {h : Experiment.Extends L R n}
    {a : Finset ↥L.nodes}

theorem output (hu : Unpriced ρ v k) (η : Pattern 2 R.region)
    (hn : n ≤ k) (z : Site) (hz : (n,z) ∈ R.nodes) :
    (restore v ∅ ρ.kernel).output ρ.kernel η n z = v.output ρ.kernel η n z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [Experiment.Rows.output,Experiment.Rows.output]
    have hs : (restore v ∅ ρ.kernel).rule n z = v.rule n z := by
      simp only [restore,dite_eq_left hz,notMem_empty,ite_false,hu n hn z hz]
    rw [hs]
    exact congrArg (fun f => (Law.array f).bind (v.rule n z))
      (funext fun d => ih (Nat.le_of_succ_le hn) _ (R.closed n z hz d))

theorem Projects.restored (a : Projects ρ h r v) (hu : Unpriced ρ v k) (hn : n ≤ k) :
    Projects ρ h (restore r ∅ ρ.kernel) (restore v ∅ ρ.kernel) := by
  have hs {P : Experiment.Layout m} (w : Experiment.Rows P B) (i z) :
      (restore w ∅ ρ.kernel).rule i z = ρ.kernel := by
    simp [restore]
  refine ⟨⟨fun z _ => hs v _ _,fun i z _ => (hs v _ _).trans (hs r _ _).symm⟩,?_⟩
  intro σ z d
  exact (output hu _ hn _ (R.closed n z.val (h.node 0 _ ((L.base _).mpr z.property)) d)).trans
    (a.agrees σ z d)

def restrict (v : Experiment.Rows R B) (L : Experiment.Layout m)
    (hr : L.region = R.region) (H : Word B m → Law B) (n : ℕ) :=
  v.collapse L n H (Experiment.Layout.coerce_measurable hr)

theorem project (h : Experiment.Extends L R n)
    (hr : L.region = R.region) (hu : Unpriced ρ v k) (hn : n < k) :
    Projects ρ h (restrict v L hr ρ.kernel n) v := by
  refine ⟨⟨fun z hz => hu _ hn _ (h.node 0 _ ((L.base _).mpr hz)),fun _ _ _ => rfl⟩,?_⟩
  intro σ z d
  simp only [restrict,Experiment.Rows.collapse,Experiment.Layout.coerce_read]

end Window

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
