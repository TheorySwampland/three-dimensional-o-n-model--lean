module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Initial.Exponential
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Probe.Ordinary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Socket
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Cylinder.Read

/-! The actual ordinary table pays for local exponential integrability without any zero-location hypothesis on the moving law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Moving

open MeasureTheory Network Network.Flow Finset Metric Critical
open Flow.Slot (Local Mass point)
open Reference (Reader)
open Stress.Shear.Net.Law (memLp_product)
open Packing (Points cube)
open scoped Classical

variable {κ A : Type} [Fintype A] {F : Network.Flow.Frame κ} {u q d Δ σ : ℝ}
    {μ : FieldLaw 2} {Z : Field 2 → ℝ} {L : Table.Map (Local F u)}
    {g : Layout F u q} {η : Wide} {Y : A → Mass F u} {T : Reader A}

open Critical.Interaction (Kernel)
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Probe (Ordinary)
open Letter.Period.Magnetic.Initial.Window (encoded)

variable {K : Critical.Interaction.Kernel 2} {o : F.Tables}
    (g) (hA : 1 ≤ F.protect) (hu : u < 1/2)

include hA hu in
theorem ordinary_reads (ho : Ordinary η o K d) (hs : Mobius.Table.Symmetric K) :
    ∃ L, Reads g η d L K := by
  let L := (Cylinder.reader (F := F) hA hu η).read F.ratio.property F.cost_pos F.period_pos
    (F.put o η.width (F.slice o η.width))
  refine ⟨L,?_⟩
  intro k c x hx
  let w := g.diagram c x
  have hp : Plain w.val := by
    unfold w
    rw [g.diagram_val _ hx]
    exact fun _ => rfl
  have he : encoded d w.val =
      (∏ i, (g.unitAt x i).val^d) • Mobius.Table.monic c x := by
    unfold w
    rw [g.diagram_val _ hx]
    exact Short.Free.encode_monic d _
  change Cylinder.read hA hu η o (F.slice o η.width) (point η w) = _
  rw [Cylinder.read_point,F.put_slice,ho w.val ⟨w.property.1,w.property.2.1⟩ hp,he,
    map_smul,smul_eq_mul,Mobius.Table.value_monic hs _ hx.injective]

include g hA hu in
theorem Bounded.of_ordinary (ho : Ordinary η o K d) (hs : Mobius.Table.Symmetric K)
    (hw : Admissible F η d) (hm : RepresentsCompactMoments μ K)
    (hp : Collision.HasProducts μ) : Bounded q μ := by
  obtain ⟨L,hL⟩ := ordinary_reads g hA hu ho hs
  exact Bounded.of_reads hL hw hm hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Moving
end
