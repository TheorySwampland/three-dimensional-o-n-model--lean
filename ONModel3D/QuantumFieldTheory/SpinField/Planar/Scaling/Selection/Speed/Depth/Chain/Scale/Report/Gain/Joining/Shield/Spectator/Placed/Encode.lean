module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed.Graft
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Similarity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Probe.Ordinary

/-! Identify the full marked polynomial before its last scalar evaluation. Joining any disjoint ordinary block then multiplies this exact polynomial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed

open Network Network.Flow Finset
open QFTInfra.Foundation (Point)
open Network.Flow.Mark (Book Agrees Similar encode word)
open Network.Flow.Mark.Tree (nodes nodes_join mem_nodes Insertion exclusion free_irrefl)
open Mobius.Table (Kit)
open Critical (Spacing)
open Equator.Rigid (normalizedKernel)
open scoped Classical

variable {κ : Type} {F : Frame κ} {b : Book κ} {Δ u v : ℝ} {w z : Flow.Family}
    {k : Kit κ} {Q : FieldLaw 2}

open Speed.Depth.Radial.Magnetic.Word
open Mobius.Table (kids_eq tree_stretch kids_data)
open Network.Flow.Grade (law law_agrees law_similar)
open Letter.Period.Magnetic.Initial.Place (Valid)
open Letter.Period.Magnetic.Initial.Window (encoded)

variable [Fintype κ] {D : Module.End ℝ (κ → ℝ)}
  (hf : Fit F) (he : F.ends = b.ends) (hp : F.Prints Δ k)
  (hd : ∀ i j, k.entry i j = Book.entry D i j)
  (hk : (Stress.magneticExtension (normalizedKernel Q)).IsConformal fun _ => Δ)

local notation "K" => normalizedKernel Q
local notation "L" => Grade.law K Δ
local notation "T" => Free.reading Q Δ k F.ratio.val

include hf he hp hd hk

set_option maxHeartbeats 800000 in
theorem encode_reading (hw : Legal F.protect F.ratio.val w.2) :
    encode Δ (b.state L D F w) = T (Free.data w) := by
  have hx : Diagram.Valid F.protect F.ratio.val (Mark.Tree.data w) :=
    valid_draw hf.one F.ratio_ge hf.ratio (P := kinds w) (fun _ => rfl) hw
  change _ = T (Mark.Tree.data w)
  rw [Free.reading,kids_eq (one_lt_two.trans_le (Book.bound hf)) hf.ratio hx,
    Book.state,Book.code,Cut.Scheme.program,Diagram.Forest.roots,Mark.Source.merge,map_prod]
  obtain ⟨ε,m⟩ := Geometry.margin b.inner b.outer
  exact prod_congr rfl fun j _ =>
    Book.encode_branch m hf hx he hp hd (law_agrees _ _) (law_similar hk) _ j (card_le_univ _)

theorem ApartFrom.reading (h : ApartFrom F w z)
    (hw : Valid F w) (hz : Valid F z) (hw' : Flow.Plain w) :
    Flow.plot K Δ k F.ratio.val (Flow.join w z) =
      Mobius.Table.value K (T (Free.data z) * encoded Δ w) := by
  have hl := Legal.join hw.1 hz.1 fun i j => Or.inl (h i j)
  have ht := (law_agrees K Δ) _ (b.interior L D hf hl)
  rw [h.state hf hw.1 hz.1,b.plain L D hf hw.1 hw',map_mul (encode Δ),
    encode_reading hf he hp hd hk hz.1,mul_comm ((encode Δ) (word ℝ w))] at ht
  rw [← Flow.reference_eq hl,b.state_eq _ _
    (Book.printed_reference hf he hp hd (law_agrees K Δ) (law_similar hk)) hl
    (Slot.tuned_join F hw.2 hz.2)]
  rw [h.state hf hw.1 hz.1,b.plain L D hf hw.1 hw']
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed
end
