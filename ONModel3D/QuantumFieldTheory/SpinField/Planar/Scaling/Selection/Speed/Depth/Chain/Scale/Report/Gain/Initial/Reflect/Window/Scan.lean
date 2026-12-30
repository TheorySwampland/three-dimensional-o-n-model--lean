module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Window.Time
import Mathlib.Tactic.Positivity

/-! Every translated history is covered by the same enlarged logarithmic time interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Window

open Filter MeasureTheory Reference Carrier Readout Stage
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Recovery.Layer.Band.Tree (extent)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Real (log sqrt)
open Shape (Physics Request Stock)
open Reflect.Source (Meter Known Evidence History Archive Claim)
open Meet (PositiveScale)
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {a b m h r₀ B J k n i : ℕ} {K : Channel (width h) A} {hk : Meet.Mixing.Interior K}
    {L σ C D E c η κ α y u ε U V W : ℝ} {j : ℤ} {β : Group3 →* Equiv.Perm A}
    {l : Filter ℕ} {w : ℕ → ℝ} {x : Test w L} {P : Physics} {s : Request P B y u ε}
    {p q : ℕ → ℤ → Letters A} {f g : ℕ → ℤ → ∀ r, Word A r → ℝ}

variable {r : Tier.Route A (Word A h)} {e : A ≃ A}

theorem scan (hw : PositiveScale l w) (hσ : σ ∈ Set.Ioc (0:ℝ) 1) (a : ℕ)
    (hA : Archive P.ν r η κ α D) (hX : Opening.Access P.ν r η κ α D e l w m p q) :
    ∃ U > (0:ℝ), ∃ E ≥ P.cost, ∃ J : ℕ,
    ∀ W ≥ U, ∀ L : ℝ, ∀ᶠ x in sample l w m L, near p q a (W+W) x →
      ∀ j : ℤ, (j.natAbs:ℝ) ≤ W*(1-log x.2) →
        distance 2 a (atTime p x j) (atTime q x j) ≤ scale σ x ∧
        History (atTime p x j) (atTime q x j) E J (scale σ x) := by
  obtain ⟨U,hU,E,hE,J,hh⟩ := hA a P.cost
  refine ⟨U,hU,E,hE,J,?_⟩
  intro W hW L
  have hu := hX σ hσ 1 one_pos 1 one_pos W (hU.trans_le hW) L
  have hx := Gain.radius hw m L
  filter_upwards [hu,hx.pos,hx.zero.eventually_le_const one_pos,
    (Opening.small hw hσ.1 m L).eventually hh] with x hu hx hx' hv hn j hj
  obtain ⟨k,hk,hh⟩ := hv
  have hk' := scaled (x := x) hx hx' hσ hU.le hW hk
  have hready := hu j hj k hk'
  have hlead : Trace.Leading P.ν h r η κ α D (fun _ => True) k (Opening.chain p x j) := by
    rcases hready.lead with h|⟨h₁,h₂,_⟩
    · exact Or.inl h
    exact Or.inr ⟨h₁,h₂,trivial⟩
  have hdist (i : ℕ) (hi : i ≤ k) :
      distance 2 a (Opening.chain p x j i) (Opening.chain q x j i) ≤ scale σ x :=
    (hn _ (Opening.shift_bound hi hj hk')).trans (Opening.span hx hx' hσ).1
  have hh' := hh _ _ hlead hready.1.1 hdist
  have h₀ (p : ℕ → ℤ → Letters A) : Opening.chain p x j 0 = atTime p x j := by
    simp [Opening.chain,atTime]
  have h' := hdist 0 (Nat.zero_le _)
  rw [h₀,h₀] at h' hh'
  exact ⟨h',hh'⟩

end Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
