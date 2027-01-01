module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signed.Restart.Tests

/-! Restrict signed physical columns to a visiting sequence while preserving the bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signed.Restart

open Critical MeasureTheory Reference Filter Stress
open Letter.Packet.Field (Model)
open Critical.Interaction (Kernel)
open Equator.Rigid (normalizedLaw normalizedKernel)
open Recovery.Letter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    [TopologicalSpace (A × Tag.Bits)] [OpensMeasurableSpace (Site → A × Tag.Bits)]
    {m : ℕ} {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m (A × Tag.Bits)}
    {I : Type} {l : Filter I} {P : I → FieldLaw 2} {d₁ : I → ℝ}
    {q₁ : I → Letters (A × Tag.Bits)} {U : Reader (A × Tag.Bits)}
    {F : I → Reference.Source} {T : I → Reference.Table (A × Tag.Bits)}

theorem Columns.along (z : Columns l Q Δ v U P d₁ q₁ F T)
    {L : Type} {b : Filter L} {x : L → I} (hx : Tendsto x b l) :
    Columns b Q Δ v U (P ∘ x) (d₁ ∘ x) (q₁ ∘ x) (F ∘ x) (T ∘ x) := by
  obtain ⟨k,D,C,h,hk,hb,ha⟩ := z.physical
  refine ⟨hx.eventually z.real,⟨k ∘ x,D,C,hx.eventually h,
    fun n a t ht => (hk n a t ht).comp hx,?_,?_⟩,hx.eventually z.signed,
    z.center.comp hx,z.dimension.comp hx⟩
  · intro n a S hS hi
    obtain ⟨B,hh⟩ := hb n a S hS hi
    exact ⟨B,hx.eventually hh⟩
  intro t ht
  obtain ⟨B,hB,r,hr,hr',n,c,d,hu,W,hW,hv⟩ := ha t ht
  exact ⟨B,hB,r,hr,hr',n,c,d,hu,W,hW,hx.eventually hv⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signed.Restart
end
