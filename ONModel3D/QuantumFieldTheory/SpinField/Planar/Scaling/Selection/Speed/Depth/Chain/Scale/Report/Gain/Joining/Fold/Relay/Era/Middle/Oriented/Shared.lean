module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Pairing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Oriented.Exterior

/-! The ordinary and axial tests use one price before the logarithmic depths are chosen. Their accuracy and test heights remain independent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Oriented

open Critical Filter Network Reference TreeJet WordJet
open Network.Flow.Mark (Book)
open Survey (Index)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Real (exp)
open Magnetic.Word.Geometry (Ready)
open scoped Classical Topology

variable {A X κ : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m g s j k C B M : ℕ} {U : ℤ → Reference.Expansion ℕ A X} {K : Channel (width m) A}
    {mark : Fin 2 → A → ℝ} {F : Flow.Frame κ} {b : Book κ} {α σ W G G' δ H : ℝ}
    {hb : Baseline U s (-(j:ℤ))}

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {l : Filter ℕ} {w : ℕ → ℝ} {hbase : ∀ s n, Baseline U s n}
    {V : ℕ → ∀ j : ℕ, X → X → (↥(box (j^2)) → A) → Direction}

private theorem enlarge {J : ℕ} (h : Paired K g mark hb (V s j) F b α B J k M σ W G δ H)
    (hW : 0 ≤ W) (hG : G ≤ G') : Paired K g mark hb (V s j) F b α B J k M σ W G' δ H := by
  refine fun t ht x y hx hy u hu ha c hv hz r hr => ?_
  obtain ⟨hs,ho⟩ := h t ht x y hx hy u hu ha c hv hz r hr
  obtain ⟨I,hI,T,f₀,f,hT,hO,hf,hY,hX⟩ := hs
  refine ⟨⟨I,hI,T,f₀,f,hT,hO,fun i => (hf i).trans ?_,hY,hX⟩,ho⟩
  exact Real.exp_le_exp.mpr (add_le_add (mul_le_mul_of_nonneg_right hG hW) le_rfl)

theorem shared (hw : Meet.PositiveScale l w)
    (ho : Lag.Puncture.Middle.Window l w U V K g mark F b α hbase)
    (hr : Lag.Puncture.Middle.Recovery l w U K g mark F b α hbase)
    (hd : Lag.Puncture.Middle.Double.Window l w U K mark F b α hbase)
    (B : ℕ) (hσ : 0 < σ) :
    ∃ E ≥ (1:ℝ), ∀ᶠ D in atTop,
      ∀ k C M M' : ℕ, 2 ≤ C → ∀ δ > (0:ℝ), ∀ H H' : ℝ, ∀ᶠ s in l,
      let j := Meet.depth w D s
      Paired K g mark (hbase s (-(j:ℤ))) (V s j) F b α B (C*j) k M σ (Meet.window w s) E δ H ∧
      Exterior K mark (hbase s (-(j:ℤ))) F b α B C k M' σ (Meet.window w s) E δ H' := by
  obtain ⟨G,hG,h₁⟩ := pairing ho hr B hσ
  obtain ⟨G',_,h₂⟩ := hd B σ hσ
  refine ⟨max G G',hG.trans (le_max_left ..),?_⟩
  filter_upwards [h₁,h₂] with D h₃ h₄ k C M M' hC δ hδ H H'
  filter_upwards [h₃ k C M (by omega) δ hδ H,h₄ k C M' hC δ hδ H',
    hw.window_top.eventually_ge_atTop 0] with s hs ht hw'
  exact ⟨enlarge (V := V) hs hw' (le_max_left ..),increase ht hw' (le_max_right ..)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Oriented
end
