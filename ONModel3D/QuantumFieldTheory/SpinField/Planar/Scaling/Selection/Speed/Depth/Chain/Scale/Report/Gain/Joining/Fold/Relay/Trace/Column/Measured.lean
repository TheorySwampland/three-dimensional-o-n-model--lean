module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Column.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Column.Permit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Epoch.Physical.Return
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Posterior.Envelope
import Mathlib.Tactic.Positivity

/-! Dilation, displacement and truncation preserve the same center and the same original insertion at every physical step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Column

open Critical Filter MeasureTheory Reference WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open TreeJet (late table)
open Real (exp)

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m N D : ℕ} {l : Filter ℕ} {T : ℕ → ℕ} {σ : ℝ}
    {K : Channel (width m) A} {γ : Group3 →* Equiv.Perm A}
    {q : ℕ → ℤ → Letters A} {U : ℤ → Expansion ℕ A X}

open TreeJet (Baseline Consistent Production late_high Kernel)
variable [Nonempty A] {c : ℕ}

def Costs (Q : TreeJet.Model (↥(Layout.domain m c) → A)) (k : ℕ)
    (V : Word A (c^2) → Direction) (σ H M : ℝ) :=
  Epoch.Returns Q k V σ H (accuracy m σ M) ∧ Travel Q k V H (Record.radiusCost m + M)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6144 in
theorem measured (hu : Exchange.Inputs l T K γ q U) (hc : 1 ≤ c)
    (hd : TreeJet.Layout.budget m N ≤ D) (k : ℕ) (hσ : 0 < σ) (H M : ℝ)
    (W : ℕ → ∀ j : ℕ, X → X → Word A (j^2) → Direction)
    (hW : ∀ n ≥ 2, ∀ ε > (0:ℝ), ∀ᶠ z : ℕ × ℕ in late l T,
      ∀ x : X, ‖x‖ ≤ 1 → ∀ y : X, ‖y‖ ≤ 1 →
        Potential.Posterior.Envelope (q z.1 (-(z.2:ℤ))) k (2*n)
          (exp (ε*z.2)) (W z.1 z.2 x y)) :
    ∀ᶠ z : ℕ × ℕ in late l T, Homogeneous (q z.1 (-(z.2:ℤ))) →
      ∀ hU : Baseline U z.1 (-(z.2:ℤ)), ∀ x : X, ‖x‖ ≤ 1 → ∀ y : X, ‖y‖ ≤ 1 →
        Costs (table hU (Layout.domain m (c*z.2)) x) k
          (Potential.Posterior.crop (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left z.2 hc) 2)
            (W z.1 z.2 x y)) σ H M := by
  let q₀ := fun s => q s ∘ Dilate.layer c
  have hp := Dilate.production hu.production hc
  have hq : ∀ s i S, Profile.base ∘ Profile.test (U ∘ Dilate.layer c) s i (S := S) =
      Meet.Mixing.mean (q₀ s i) S := fun s i => hu.base s (Dilate.layer c i)
  obtain ⟨n,hn,h₁⟩ := Epoch.returns hp hq hd k hσ H (accuracy m σ M)
  obtain ⟨r,hr,h₂⟩ := transport hp (Dilate.shifted hu.shifted hc) hq hd k H
    (Record.radiusCost m + M)
  filter_upwards [(Dilate.higher hc).eventually h₁,(Dilate.higher hc).eventually h₂,
    hW n hn _ (half_pos hσ),hW r hr _ (half_pos one_pos)]
    with z hret htrav he₁ he₂ hh hU x hx y hy
  have hJ : z.2 ≤ c*z.2 := Nat.le_mul_of_pos_left _ hc
  have hs : ∀ ε > (0:ℝ), exp (ε*z.2) ≤ exp (ε*(↑(c*z.2):ℝ)) :=
    fun ε hε => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hJ) hε.le)
  let V := Potential.Posterior.crop (Nat.pow_le_pow_left hJ 2) (W z.1 z.2 x y)
  have e₁ := ((he₁ x hx y hy).lifted (Nat.pow_le_pow_left hJ 2)).mono
    le_rfl le_rfl (hs _ (half_pos hσ))
  have e₂ := ((he₂ x hx y hy).lifted (Nat.pow_le_pow_left hJ 2)).mono
    le_rfl le_rfl (hs _ (half_pos one_pos))
  have eq : q₀ z.1 (-((c*z.2:ℕ):ℤ)) = q z.1 (-(z.2:ℤ)) := by
    rw [show q₀ z.1 = q z.1 ∘ Dilate.layer c from rfl,Function.comp_apply,Dilate.exact_layer hc]
  have hQ : Homogeneous (q₀ z.1 (-((c*z.2:ℕ):ℤ))) := eq.symm ▸ hh
  have hi := hu.baseline z.1 (Dilate.layer c (-((c*z.2:ℕ):ℤ)))
  have hj : Consistent (U ∘ Dilate.layer c) z.1 (-((c*z.2:ℕ):ℤ)) := hu.consistent z.1 _
  have ht : table (U := U ∘ Dilate.layer c) hi (Layout.domain m (c*z.2)) x =
      table hU (Layout.domain m (c*z.2)) x := by
    simp only [TreeJet.table,Function.comp_apply,Dilate.exact_layer hc]
  rw [← ht]
  refine ⟨hret hi hQ x hx V ?_,htrav hi hj hQ x hx V ?_⟩
  · rw [eq]
    exact e₁
  rw [eq]
  exact e₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Column
end
