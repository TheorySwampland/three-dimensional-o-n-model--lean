module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Narrow.Secure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Narrow.Splice
import Mathlib.Tactic.Linarith

/-! Pass from ordinary predictions to the measured graph comparison.
Every constant is fixed before the common depth multiple, and every
finite prediction at that depth uses the same retained graph. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact

open Filter Meet Network
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (Margin)
open scoped Classical

variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Flow.Frame κ} {b : Book κ}
    {ε β C K₀ c₀ : ℝ} {a A : ℕ → ℝ} {N : ℕ → ℕ} {l : Filter ℕ}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {p : ℕ → ℕ → List Signal.Mark → X → WordJet.Direction}
    {y : ℕ → X} {Z : ℕ → Table.Map F.Tone} {R : ℕ → F.Tone → ℝ}

set_option maxHeartbeats 1300000 in
omit [NormedSpace ℝ X] in
theorem WordReports.reports (h : WordReports l y a F b β ε p Z)
    (ha : PositiveScale l a) (hy : ∀ᶠ s in l, ‖y s‖ ≤ a s)
    (hr : Weight.Room l a A N) (ho : Ordinary l F b A N p R ε C K₀ c₀)
    (hA : 2 ≤ F.protect) (hB : F.protect^2 < F.ratio.val)
    (hm : Margin ε b.inner b.outer) :
    Reports l y a F b.base β b.inner b.outer (Short.read b.unit b.base b.left b.right p) Z := by
  obtain ⟨n,T,hb⟩ := Cut.scheme_bound b.base b.inner b.outer
  have hw : ∀ t : F.Tone, (b.scheme (form t)).Bounded n T := fun t => hb (form t)
  intro B
  obtain ⟨K,H,c,hK,hH,hc,ht⟩ := h B
  let M := max 4 (Cut.Wall.cost n T K)
  have hM : 4 ≤ M := le_max_left ..
  have hp : 0 < M := by linarith only [hM]
  refine ⟨max K (2*M),H+1+1,c,hK.trans (le_max_left ..),by linarith only [hH],hc,?_⟩
  filter_upwards [ht,ho.preview ha hy hr hA hB hm hw B,
    gate_small ha hc H (Cut.Wall.feeAt κ n T 1)] with D hu hi hs
  obtain ⟨U,he,hg,hx⟩ := hu
  obtain ⟨U',V,hv,hg',hx'⟩ := choose_target he hg hx
  have hj := GateRequest.secure ha hK hM hw (le_max_right ..) hs hi hv hg' hx'
  refine ⟨completed b U' V M,?_,splice β ha (hi.mono fun _ h => h.1) hx' hj⟩
  filter_upwards [hi,hv] with q hq heq
  exact heq.complete hq.1 hK hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact
