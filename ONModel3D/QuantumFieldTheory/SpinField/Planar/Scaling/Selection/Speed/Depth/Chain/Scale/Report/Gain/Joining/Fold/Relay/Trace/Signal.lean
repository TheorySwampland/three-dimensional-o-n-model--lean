module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Prefix
import Mathlib.Tactic.Positivity

/-! Read the centered signal on the original box and stop on any chosen ring, with the same measured columns at all earlier cuts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace

open Finset PowerSeries WordJet TreeJet
open scoped Classical

variable {A κ : Type} [Fintype A] [Fintype κ] {V : Finset Site}
    {Q : Model (↥V → A)} {P : Panel (↥V → A)}
    {S : System (↥V → A) κ} {d : Fee κ} {i j m n k : ℕ}
    {r w c e z c' e' z' B R M : ℝ}
    {X Y : (↥V → A) → Direction}

attribute [local instance] Panel.finite

open Real (exp)
variable {σ δ D : ℝ}

theorem Output.enlarge (h : Output Q P k r w X c e z) (hw : 0 ≤ w) (ht : 1 ≤ B) :
    Output Q P k r w X (B*c) (B*e) (B*z) := by
  obtain ⟨f,hf,hm⟩ := h
  exact ⟨f,hf.mono (Set.Subset.refl _) (le_mul_of_one_le_left hf.link.left.nonneg ht)
    (le_mul_of_one_le_left hf.link.nonneg ht),
    hm.trans (le_mul_of_one_le_left ((mul_nonneg hw (P.charge.mass_pos k r f)).trans hm) ht)⟩

theorem signal (h : Route S d n) (hi : i ≤ n) (hp : d.Paid 1 0 e)
    (hn : m+i ≤ d.m) (hb : 1 ≤ B) (hr : 1 ≤ R) (hu : d.rate B ≤ 1)
    (hM : 0 ≤ M) (hσ : 0 < σ) (ht : d.r = Arm.test σ d.k j)
    (u : (↥V → A) → (h.panel 0).I) (hu₀ : (h.panel 0).kernel = Kernel.reveal u)
    (hl : Located (h.panel 0).kernel (h.panel 0).region)
    (hs : S.law.Faithful (h.panel 0).kernel d.k d.r δ d.η)
    (hδ : 0 ≤ δ) (hd : δ ≤ 1) (he : d.η ≤ 1)
    (f : (h.panel 0).I → Direction) (hD : 0 ≤ D) (hz : 6*D ≤ d.B^m)
    (hf : ∀ x, testNorm d.k d.r (f x) ≤ D)
    (hX : ∀ a < i, ∀ b, ∀ l ≤ d.k,
      |coeff l (S.column B R (center S.law (f ∘ u)) a b)| ≤ M) :
    Output S.law (h.panel i) d.k d.r (volume B R i) (center S.law (f ∘ u))
      (exp (σ*j)*(count κ i ((d.k+1:ℝ)*M)*d.B^(m+i)))
      (exp (σ*j)*(count κ i ((d.k+1:ℝ)*M)*d.ξ))
      (exp (σ*j)*cost d R (6*D) e i ((d.k+1:ℝ)*M)) := by
  obtain ⟨g,hg,hc⟩ := h.start m u hu₀ hl hs hδ hd he f hD hz hf
  have hh := expansion (h.shorten hi) hp hn hb hr hu
    (show 0 ≤ (d.k+1:ℝ)*M by positivity) hg hc
    (fun a ha b => ht.symm ▸ column hσ j (hX a ha b))
  exact hh.enlarge (by unfold volume; positivity) (Real.one_le_exp_iff.mpr (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace
end
