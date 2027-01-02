module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Window.Test

/-! All extensions of the retained word probabilities give the same doubled partition. Fix the extension on the compact probes of the actual reader. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Window

open Finset MeasureTheory StatisticalMechanics Critical Reference
open Equator.Rigid (normalizedLaw)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Translation.Placement (Index Decoder tests Outer install)
open Recovery.Smooth.Exterior.Ball (Compact values)
open Recovery.Letter (Word)
open Joining.Experiment.Reading (shrink)
open QFTInfra.Foundation (Point)
open Inversion (outside decode probe amount)
open scoped Classical

variable {v i : Site} {m n N R K : ℕ} {Δ : ℝ}

open UniqueCFT.Report (Law)
open Translation (Tilt)
open Recovery.Layer.Match
variable {A : Type} [Fintype A] {Y : Reader (Word A m)}
    {μ Q : FieldLaw 2} {τ : ℝ} (a : Decoder Index (Word A m))

def channel (Δ : ℝ) (R : ℕ) (v : Site) (hk : 2 ≤ K) :
    Sensor (Probe → ℝ) (Word A m) where
  read p i := a.law (coordinates Δ m (m+R+1) v i hk p)
  measurable _ x := (a.measurable x).comp (measurable_coordinates ..)

variable [MeasurableSpace A] {T : Tilt (Word A m)}

theorem restores (h : ∀ ω, a.law (values tests ω) = Y.law ω)
    (d : Outer μ Y n N T.zone) (hz : T.zone ⊆ box N)
    (Δ : ℝ) (v : Site) (R : ℕ) (hk : 2 ≤ K) :
    Restores (channel a Δ R v hk) (install d) T Δ v R K := by
  intro i hi ω
  obtain ⟨hi,hx⟩ := mem_sdiff.mp hi
  have ht : i-v ∉ box (Square.erase K (m+R+1)) :=
    fun h => hx (by simpa only [add_sub_cancel] using (mem_move v _).mpr h)
  rw [Translation.Placement.central d (hz hi)]
  change a.law (coordinates Δ m (m+R+1) v i hk _) = _
  rw [coordinates_center hk ht]
  exact h ((shrink Δ m ω).comp (Reference.translate i))

variable [MeasurableSingletonClass A] {U : Sensor (Probe → ℝ) (Word A m)}

theorem unique_pair (hP : Sphere.Positive Q Δ) (hΔ : Stress.ConformalLaw Q Δ)
    (hp : Translation.Positive T τ)
    (h : ∀ ω, a.law (values tests ω) = Y.law ω)
    (d : Outer (normalizedLaw Q) Y n N T.zone) (hz : T.zone ⊆ box N)
    (hk : 2 ≤ K) (hu : Restores U (install d) T Δ v R K) :
    ((two U doubled T (normalizedLaw Q) Δ (saved T v R K)).partition τ).re =
      common (row (channel a Δ R v hk) T (saved T v R K) τ) (normalizedLaw Q) Δ := by
  rw [← paired_partition U doubled T (Z := saved T v R K) hp sdiff_subset]
  have hc := restores a h d hz Δ v R hk
  exact Inversion.canonical (Sphere.positive_map hP _) hΔ (row_measurable ..)
    (row_measurable ..) fun ω =>
      (row_center U T hu τ ω).symm.trans (row_center _ T hc τ ω)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Window
end
