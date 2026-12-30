module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Limit.Canon

/-! With a uniform layer budget, convergence on the indicators of
full boxes gives convergence by common finite local approximations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal

open Filter Finset MeasureTheory Reference Contact
open Feedback (summed)
open Selection.Meet Selection.Meet.Reading
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical RealInnerProductSpace Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ι : Type*} {l : Filter ι} {p : ι → Letters A} {q : Letters A}
    {V : ∀ i, Hilbert (p i)} {W : Hilbert q} {k : ℕ} {d D : ℝ}

theorem follows_of_box [l.NeBot] (hp : Words l p q)
    (h₀ : ∀ i S x, 0 < entries (p i) S x) (h₁ : ∀ S x, 0 < entries q S x)
    (hk : 1 ≤ k) (hd : 0 < d)
    (hf : ∀ᶠ i in l, Decays (p i) (2*k) d D (canon (h₀ i) (V i)))
    (hb : ∀ n, ∀ x : Word A n,
      Tendsto (fun i => ⟪(Hilbert.tests (p i)).word (box n) x,V i⟫) l
        (𝓝 ⟪(Hilbert.tests q).word (box n) x,W⟫)) : Follows l p q V W := by
  have hinner (r : ℕ) :
      Follows l p q (fun i => Carrier.inner (h₀ i) (V i) r) (Carrier.inner h₁ W r) := by
    cases r with
    | zero => exact Follows.zero
    | succ n =>
      simp only [Carrier.inner,localize_expand]
      exact follows_expand fun x => ((hp _ x).inv₀ (h₁ _ x).ne').mul (hb n x)
  have hc (r : ℕ) (y : Word A r) :
      Tendsto (fun i => canon (h₀ i) (V i) r y) l (𝓝 (canon h₁ W r y)) := by
    simp only [canon,average_word,inner_sub_right]
    exact ((hp _ y).inv₀ (h₁ _ y).ne').mul
      ((hb r y).sub ((follows_word _ y).inner hp (hinner r)))
  have hlim := follows_layers hp h₀ h₁ hk hd hf hc
  have hq := decays_limit hp h₀ h₁ (by omega : 0 < 2*k) hf hc
  rw [summed_canon h₁ hk hd hq] at hlim
  exact hlim.congr (hf.mono fun i hi => summed_canon (h₀ i) hk hd hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal
end
