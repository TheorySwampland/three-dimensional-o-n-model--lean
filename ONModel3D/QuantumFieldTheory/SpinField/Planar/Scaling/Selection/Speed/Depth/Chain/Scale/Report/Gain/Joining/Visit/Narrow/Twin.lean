module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Narrow.Following
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Narrow.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Endpoint

/-! The two targets are read in identical graph units. At a restart
the next record is active on every retained label. At a stationary
point the restored kernel determines the very same realization as
the widened table, including its gate entries. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Linked

open Filter Asymptotics Reference Meet Network
open Meet.Mixing (mean)
open Critical.Interaction (Kernel)
open Network.Flow.Mark (Book)
open Magnetic.Word
open Magnetic.Word.Geometry (Ready)
open Magnetic.Word.Contact (marks stationaryPoint)
open scoped Classical

variable {A X ι : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype ι] [DecidableEq ι] {F : Flow.Frame ι} {b : Book ι}
    {k n : ℕ} {K : Channel k A} {u : Letters A}
    {l : Filter ℕ} {w J : ℕ → ℝ} {D : Detector A X} {κ : ℝ}
    {p q : ℕ → ℤ → Letters A} {Y : ℕ → Signal.Mark → ℕ × Finset Site} {m : Fin 2 → A → ℝ}
    {R : ℕ → F.Tone → ℝ} {Z : ℕ → Network.Table.Map F.Tone}
    {β ε C B L c : ℝ}

theorem restarted (h : Linked l w n K u κ D (fun i => q (i+1)) q)
    (hJ : Common l w J) (hn : (fun s => w (s+1)) =O[l] w)
    (he : Contact.Endpoints K Y m (fun i => q (i+1)) l F b (Meet.Weight.threshold w J) (Meet.Weight.actual w J)
      (fun i => R (i+1)) ε C B L c)
    (hz : Magnetic.Word.Layer.Records l F β (Meet.Weight.threshold w J) R Z) :
    Exchange.Endpoint K Y m (fun i => q (i+1)) l F b (size D (fun i => q (i+1)) q w n)
      (Meet.Weight.actual w J) (fun i => Z (i+1)) β ε C B L c :=
  Exchange.following he (h.graph_room hJ).1 (hz.following h.speed hJ hn le_rfl h.length)

theorem on_kernel (h : Linked l w n K u κ D p q)
    (hJ : Common l w J) {G : ℕ → Kernel 2} {δ : ℕ → ℝ}
    (he : ∀ᶠ i in l, ∀ t : F.Tone, F.size t ≤ Meet.Weight.threshold w J i →
      ∀ j ∈ Finset.Icc (Meet.Weight.start C (F.size t)) (Meet.Weight.actual w J i), ∀ v, Ready ε t j v →
        let T := Survey.panel K (Y j) m (marks b t j v)
        let P := mean (p i (-(j:ℤ))) T.sites
        T.Positive P ∧ T.Restores P (stationaryPoint (G i) (δ i) b t v) j B L c)
    (hz : ∀ᶠ i in l, ∀ t : F.Tone, ∃ r : Contact.Realization b t,
      r.point = stationaryPoint (G i) (δ i) b t ∧
      Z i t = (Magnetic.Word.Layer.load F β t)⁻¹ * r.value) :
    Exchange.Endpoint K Y m p l F b (size D p q w n) (Meet.Weight.actual w J) Z β ε C B L c :=
  Exchange.fixed (z := fun i t => stationaryPoint (G i) (δ i) b t)
    (h.graph_room hJ).1 he hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Linked
