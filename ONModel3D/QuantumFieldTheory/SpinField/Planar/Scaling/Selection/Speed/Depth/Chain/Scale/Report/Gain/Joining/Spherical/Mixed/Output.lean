module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Program

/-! The native labels vary measurably with both charts. Condition on
the finite vector of tag multiplicities before evaluating the actual program. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network
open Speed.Depth.Radial.Magnetic.Word
open Critical.Interaction (Kernel)
open Stress (magneticExtension magneticExtension_spin)
open QFTInfra.Foundation (radius)
open MeasureTheory

namespace Borel

variable {K : Kernel 2} {δ : ℝ} {X : Type} [MeasurableSpace X]
    {κ : Type} [Fintype κ] {s : Diagram.Shape}

variable {x p : X → Diagram.Data s} {w : X → Atlas.Space}
    {z : X → Diagram.Chain s → Atlas.Space}

omit [Fintype κ] in
theorem magnetic (b : Book κ) (B : Spacing) (hx : Measurable x)
    (hp : Measurable p) (hz : Measurable z) (hw : Measurable w) (i : Cut.Atom s) :
    Measurable (fun t => labels b B (x t) (p t) (z t) (w t) i) := by
  rcases i with i|⟨i,j,y,k⟩
  · exact (measurable_pi_apply i).comp hp.fst
  have hi := (measurable_pi_apply i).comp hx.snd
  have hu := (measurable_subtypeVal.comp hi.snd).mul_const (B.val ^ j)
  have hf := hi.fst.add (hu.smul (measurable_const (a := y)))
  have hv := (measurable_pi_apply i).comp hz
  exact (measurable_change hv hw hf).prodMk
    ((((measurable_subtypeVal.comp (measurable_scale hv hw hf)).mul
      (hu.mul_const b.unit.val)).subtype_mk).prodMk measurable_const)

variable (b : Book κ) (D : Module.End ℝ (κ → ℝ)) (F : Frame κ)

def fixed (K : Kernel 2) (δ : ℝ) {n : ℕ} (P : Fin n → ℕ) (x u : Fin n → Item)
    (z : Fin n → Atlas.Space) (w : Atlas.Space) : ℝ :=
  let L := Grade.law K δ
  let a := labels b F.ratio (draw P x) (draw P u) (fun i => z (pick (chained P) i)) w
  L (Source.value L (token ℝ ∘ a) (Book.key D)
    ((b.scheme (form P)).program F.protect F.ratio.val (draw P u)))

set_option maxHeartbeats 1600000 in
theorem output (h : (magneticExtension K).IsConformal (fun _ => δ)) {n : ℕ}
    {x : X → Fin n → Item} {z : X → Fin n → Atlas.Space}
    (hx : Measurable x) (hz : Measurable z) (hw : Measurable w) (hn : ∀ t i, ‖z t i‖ = 1) :
    Measurable fun t => (Graph.assemble n (x t,⟨z t,hn t⟩)).value (w t) b (Grade.law K δ) D F := by
  let u := fun t => fun i => item (z t i) (w t) (x t i)
  have hu : Measurable u := measurable_pi_iff.mpr fun i =>
    measurable_item ((measurable_pi_apply i).comp hz) hw ((measurable_pi_apply i).comp hx)
  have he : Measurable fun q : (Fin n → ℕ) × X =>
      fixed b D F K δ q.1 (x q.2) (u q.2) (z q.2) (w q.2) := by
    refine measurable_from_prod_countable_right fun P => ?_
    have ht : Measurable fun t i => z t (pick (chained P) i) :=
      measurable_pi_iff.mpr fun i => (measurable_pi_apply _).comp hz
    have hd := (measurable_draw P).comp hu
    exact varying h (magnetic b F.ratio ((measurable_draw P).comp hx) hd ht hw)
      (Book.key D) (b.scheme (form P)) F.protect F.ratio.val hd
  have hl : Measurable fun t i => (u t i).marks :=
    measurable_pi_iff.mpr fun i => Item.measurable_marks.comp ((measurable_pi_apply i).comp hu)
  have hv := he.comp (hl.prodMk measurable_id)
  exact hv

end Borel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed
end
