module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Cubic.View
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Cubic.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Cubic.Exact.Program
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Cubic.Cost.Balance
import Mathlib.Tactic.Linarith

/-! Transfer a single raw observation estimate through the cutting program.
The charge of the entire diagram fixes the depth at which the errors can
be absorbed, while the endpoint bound fixes the number of tested labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic

open Filter Finset Network PowerSeries WordJet
open Network.Flow.Mark (Book)
open Recovery.Letter.Restart.Symmetry (Group3)
open scoped Classical

variable {κ X : Type} [Fintype κ] [DecidableEq κ]
    {F : Flow.Frame κ} {b : Book κ}
    {l : Filter ℕ} {A : ℕ → ℝ} {T : ℕ → ℕ}
    {P : ℕ → ℕ → List Signal.Mark → X → Direction}
    {R : ℕ → F.Tone → ℝ} {K D ε c : ℝ}

theorem finish_read (b : Book κ) (P : ℕ → ℕ → List Signal.Mark → X → Direction)
    (s j : ℕ) (t : F.Tone) (x : X) :
    Short.read b.unit b.base b.left b.right P s j t x =
      (Contact.code b t).finish C (Contact.fill b t (Contact.probe b P s j t x)) := by
  rw [Short.read,Contact.read,Contact.fill_eq]
  rfl

set_option maxHeartbeats 2250000 in
theorem view [NormedAddCommGroup X]
    (ho : Contact.Ordinary l F b A T P R ε D K c)
    (hp : Pair l F b A T P ε)
    (ha : 2 ≤ F.protect) (hb : F.protect^2 < F.ratio.val)
    (hm : Magnetic.Word.Geometry.Margin ε b.inner b.outer)
    (hs : ∀ a : Group3, ∃ M, Exact.Rotation b a M) :
    View l F b A T P := by
  have ha' := (by norm_num : (1:ℝ) < 2).trans_le ha
  obtain ⟨L,H,hw⟩ := Cut.scheme_bound b.base b.inner b.outer
  obtain ⟨D₀,hD,hr⟩ := ho.room ha hb hm L H
  intro N k
  obtain ⟨E,hE,τ,hτ,d,he⟩ := hp (Length.limit L N) k
  let σ := τ/4
  have hσ : 0 < σ := div_pos hτ (by norm_num)
  obtain ⟨U,_,hu⟩ := Cost.uniform ho ha' hb (fun t => hw _) hD hr N k hσ
  refine ⟨max E U,hE.trans (le_max_left ..),σ/2,half_pos hσ,d,?_⟩
  filter_upwards [he,hu] with s h₀ h₁ t ht hN j hj hd x hx a
  obtain ⟨hj₀,hj₁⟩ := mem_Icc.mp hj
  have hj₂ := (Layer.later (F.size_nonneg t) (le_max_left E U)).trans hj₀
  have hj₃ := (Layer.later (F.size_nonneg t) (le_max_right E U)).trans hj₀
  let g := Contact.probe b P s j (tone a t) x
  have hz := h₁ t ht hN j (mem_Icc.mpr ⟨hj₃,hj₁⟩) x hx (Exact.pull (motion a t) g)
    (fun w hw hL => by
      rw [show 4*σ = τ from by dsimp [σ]; ring]
      exact h₀ t ht j (mem_Icc.mpr ⟨hj₂,hj₁⟩) hd x hx w hw hL a)
  obtain ⟨_,hM⟩ := hs a
  rw [Exact.identity hM ha' hb t g] at hz
  rw [finish_read,finish_read]
  exact hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic
end
