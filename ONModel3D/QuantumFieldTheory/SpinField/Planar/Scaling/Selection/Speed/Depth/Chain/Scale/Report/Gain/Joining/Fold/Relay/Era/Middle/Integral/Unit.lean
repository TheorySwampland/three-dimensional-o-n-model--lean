module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Integral.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Arm

/-! The reference unit at each occurrence is an integer power of the same period, with precisely the recorded lattice length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Integral

open Critical Network Network.Diagram Cut
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready Allowed scene)
open Lag.Puncture
open Survey (Index)
open scoped Classical Topology

variable {κ : Type} {F : Flow.Frame κ} {b : Book κ} {t : F.Tone}
    {u : Contact.Words t} {j : ℕ} {ε : ℝ}

theorem mark_tone (hτ : ∃ v : ℤ, b.unit.val = F.period^v)
    {z : Atom (Contact.form t)} (hz : Allowed z) :
    let r := Short.size b.unit F.ratio.val (scene t) z
    (F.tone (F.octave r)).val = r := by
  obtain ⟨i,hi,_⟩ := hz.node F.ratio.val F.ratio.property.le (scene t)
  have hu : ∃ n : ℤ, Magnetic.Word.Geometry.unit F.ratio.val (scene t) z = F.period^n := by
    rw [hi,Flow.size_draw]
    let P := Flow.kinds t.val.val
    refine ⟨F.octave (t.val.val.2 (Flow.owner P i)).first +
      ((F.long*Flow.rank P i:ℕ):ℤ),?_⟩
    rw [zpow_add₀ F.period_pos.ne',zpow_natCast,pow_mul,t.property]
    rfl
  obtain ⟨n,hn⟩ := hu
  obtain ⟨v,hv⟩ := hτ
  intro r
  change F.period^F.octave r = r
  rcases z with z|z
  · exact Flow.Slot.tuned_of_power F hn
  apply Flow.Slot.tuned_of_power F (p := n+v)
  rw [zpow_add₀ F.period_pos.ne',← hn,← hv]
  rfl

local notation "p₁" => Contact.marks b t j u

theorem side_unit (hτ : ∃ v : ℤ, b.unit.val = F.period^v) (h : Ready ε t j u)
    (i : Index p₁) :
    let r := Tile.scale b u (Target.numbering b j u i)
    let a := F.tone (F.octave r)
    a.val = r ∧ ⌊a.val/(Signal.step F j).val⌋₊ = (List.get p₁ i).2.1 := by
  intro r a
  have he : a.val = r := mark_tone hτ (h.safe.allowed _ (Target.atom_mem i))
  refine ⟨he,?_⟩
  rw [he,Target.at_index h i]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Integral
end
