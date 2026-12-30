module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Harmonic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Harmonic.Tag
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Normalize.Coin.Approximation

/-! Use one finite resampling for the compact approximation requirements
of several updates. Its frequencies are fixed before the block width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup

open Critical Stress Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Recovery.Letter.Restart.Symmetry (Signed joined read_eq)
open Tag (Bits Color marginal)
open UniqueCFT.Report (Law)
open scoped Classical

variable {I J A : Type} [Fintype A]

open Recovery.Layer.Match.Normalize
open Selection.Letter.Period.Magnetic (Trigonometric)

variable [Fintype I] [Fintype J]

structure Approximation (F : (Tag.Slot I J → ℝ) → Law (A × Bits)) (L H ε : ℝ)
    (D : (Tag.Slot I J → ℝ) → Law (A × Bits)) : Prop where
  sampled : ∃ n > (0:ℕ), ∃ s > (0:ℝ), D = Harmonic.rule F n s
  balanced : Balanced D
  stable : ∃ K : ℝ, Draw.Stable D K
  smooth : ∃ B ≥ (0:ℝ), ∀ a, Noise.Control (fun x => (D x).mass a) B
  slope : ∀ a x, ‖fderiv ℝ (fun y => (D y).mass a) x‖ ≤ Fintype.card (Tag.Slot I J)*L
  close : ∀ x, ‖x‖ ≤ H → ∀ a, |(D x).mass a - (F x).mass a| ≤ ε ∧
    ‖fderiv ℝ (fun y => (D y).mass a) x - fderiv ℝ (fun y => (F y).mass a) x‖ ≤ ε

variable {F D : (Tag.Slot I J → ℝ) → Law (A × Bits)} {L H ε H' ε' : ℝ}

theorem Approximation.mono (h : Approximation F L H ε D) (hH : H' ≤ H) (hε : ε ≤ ε') :
    Approximation F L H' ε' D := by
  refine ⟨h.sampled,h.balanced,h.stable,h.smooth,h.slope,?_⟩
  intro x hx a
  obtain ⟨hf,hd⟩ := h.close x (hx.trans hH) a
  exact ⟨hf.trans hε,hd.trans hε⟩

theorem Approximation.trig (h : Approximation F L H ε D) : Trigonometric D := by
  obtain ⟨n,_,s,_,rfl⟩ := h.sampled
  exact harmonic _ _ _

theorem exists_approximation (hb : Balanced F) (hL : 0 ≤ L)
    (h : ∀ a, Noise.Control (fun x => (F x).mass a) L ∧
      ∀ x, ‖fderiv ℝ (fun y => (F y).mass a) x‖ ≤ L)
    (hH : 0 < H) (hε : 0 < ε) :
    ∃ D, Approximation F L H ε D := by
  obtain ⟨n,s,hn,hs,hg,hc⟩ := Coin.approximate hL h hH hε
  have ht := (Harmonic.through F n s).stable (fun _ => hs) (Harmonic.analytic F n s)
  exact ⟨_,⟨n,hn,s,hs,rfl⟩,hb.harmonic n s,ht,Coin.smooth F n hs,hg,hc⟩
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup
end
