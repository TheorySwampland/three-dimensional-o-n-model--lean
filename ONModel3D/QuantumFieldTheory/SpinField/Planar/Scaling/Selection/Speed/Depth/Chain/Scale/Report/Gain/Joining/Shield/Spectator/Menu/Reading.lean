module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Menu.Graph
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Menu.Socket
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Magnetic

/-! Each moving template has the fixed private-word expansion when tested
against an exterior family on the very same table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child

open Finset Network Network.Flow
open Slot (scale pairing)
open Letter.Period.Magnetic.Initial.Place (Invariant)
open Letter.Period.Magnetic.Initial.Window (shrink)
open Letter.Period.Magnetic.Recovery (Exterior)
open Letter.Period.Magnetic.Report (Grading colors vacuum)
open Acceleration.Menu (Signal Size Fits)
open Acceleration.Support (toSlot)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {κ A : Type} [Fintype A] {F : Frame κ} {u γ Δ σ : ℝ}
    {θ : Wide} {m j i b k : ℕ} {p : Flow.Pattern}
    (ℓ : ℕ) (D : Grading F m) (s : Signal A F u Δ σ)
    (h : Slot.Room F u θ γ) (hv : (scale F ℓ).val/2 < 1/2)
    (hs : Size F (scale F ℓ).val j i) (hf : Fits F u (scale F ℓ).val m j i p)

local notation "r" => Subtype.val (scale F ℓ)

set_option maxHeartbeats 1100000 in
theorem mobileGraph_value (hc : clearance F r m j i p)
    (he : r/(width m:ℝ)*F.ratio.val^k = (scale F i).val)
    (hY : ∑ a, s.input b a = vacuum F u θ)
    (o : F.Tables) (x : Table.Map F.Tone)
    (hi : Invariant F (Flow.value F.cost F.period_pos (F.put o θ.width x) θ.width))
    (hr : ∀ O, Mark.Book.Remote F O → ∀ c,
      pairing h.fit.one h.upper θ O o x (shrink h k (colors s.mark (s.input b) c)) =
        pairing h.fit.one h.upper θ O o x (mobileLeg s.R (colors s.mark (s.input b)) k x c))
    (W : Flow.Family) (hw : Exterior F (r/2) W) :
    ∑ w, pairing h.fit.one hv θ W o x (toSlot r (word ℓ D h.upper h.fit.one θ (s.input b) w)) *
        s.weight r m j i b k p w =
      pairing h.fit.one hv θ W o x (toSlot r (mobileGraph ℓ s h hs hf b k x)) := by
  let O := against ℓ h.fit.one θ (F.put o θ.width x) hv W
  have hl : 0 < u := lt_of_lt_of_le (by norm_num) h.lower
  have h₁ : ∑ w, O (word ℓ D h.upper h.fit.one θ (s.input b) w) * s.weight r m j i b k p w =
      O (mobileGraph ℓ s h hs hf b k x) := by
    rw [raw_product ℓ (s.input b) D h.upper h.fit.one θ s hY
        (consistent ℓ h.fit.one θ _ hi hv hw) hf hl,
      mobileGraph,map_smul,smul_eq_mul,mesh_product ℓ h k hs hf D hl he]
    simp only [O,against,ContinuousLinearMap.comp_apply,Acceleration.Support.toSlot_single]
    refine congrArg ((factor s j i b k)^p.size * ·)
      (mobile_product h (Acceleration.Menu.inner hs h hf) hw hv hi
        (shrink h k ∘ colors s.mark (s.input b))
        (mobileLeg s.R (colors s.mark (s.input b)) k x) ?_
        (template_open hs h hf hc) p.color)
    intro V hV c
    rw [pairing_slice]
    exact hr V hV c
  simpa only [O,against,ContinuousLinearMap.comp_apply,pairing_slice] using h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child
end
