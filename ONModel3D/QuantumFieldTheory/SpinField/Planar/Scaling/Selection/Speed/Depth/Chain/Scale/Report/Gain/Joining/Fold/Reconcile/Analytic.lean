module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Chart

/-! A common neighborhood of the measured slice works for every unprojected ladder length. No projection to the low subspace is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile

open Filter Finset Network Meet PowerSeries WordJet
open Selection.Path Selection.Path.Series
open Network.Flow (Frame Wide Tuning)
open Network.Flow.Joint.Density (bridgeMatrix)
open scoped Classical Topology

variable {ι κ : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {r : ℕ} {F : Frame κ} {N : Tuning κ} {o : F.Tables} {V : Flow.Family → ℝ}
    (B : F.Solvable ι N r o V) (u : Wide)

def readings (x : Table.Map F.Tone) := B.ladder.sampled u (F.put o u.width x)

theorem readings_analytic : AnalyticAt ℝ (readings B u) (F.slice o u.width) :=
  (B.ladder.analytic_sampled u).comp_of_eq (Flow.Slot.put_analytic o u _) (F.put_slice o u.width)

theorem measured (hp : F.Paid N F.bound) :
    ∀ᶠ x in 𝓝 (F.slice o u.width), ∀ j a c,
      armRead j a c (readings B u x) = atBase B u j a c x := by
  filter_upwards [Lag.sampled_value B.ladder rfl u] with x hx j a c
  refine (congrArg (fun z : ℝ => (1/2:ℝ)^j * ((1/2:ℝ)^j * z)) (hx (j,a,c))).trans ?_
  rw [atBase,openArm]
  have he (Y : Flow.Family → ℝ) : B.ladder.form Y (j,a,c) =
      F.rung (j+1) * ∑ i, bridgeMatrix F Y (j+1) a i * B.twin.form Y (i,c) :=
    Lag.rung_value Y hp B.twin rfl j a c
  rw [he,← compensation F j]
  simp only [mul_assoc]

theorem analytic (hp : F.Paid N F.bound) :
    ∀ᶠ z in 𝓝 (F.slice o u.width), ∀ j a c, AnalyticAt ℝ (atBase B u j a c) z := by
  filter_upwards [(readings_analytic B u).eventually_analyticAt,
    eventually_eventually_nhds.mpr (measured B u hp)] with z hz hh j a c
  have ha := ((armRead j a c).analyticAt (𝕜 := ℝ) (readings B u z)).comp hz
  exact ha.congr (hh.mono fun x hx => hx j a c)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile
end
