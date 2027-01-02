module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Location
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Access
import Mathlib.Tactic.Linarith

/-! The geometric thresholds and the two reference prices hold on
the same cofinal interval of levels. The scale comparison is required
only in the upper band. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive

open Critical Reference Filter Real
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open TreeJet (late)
open scoped Classical Topology

variable {m N n₀ : ℕ} {l : Filter ℕ} {T : ℕ → ℕ}

theorem thresholds (hm : 1 < width m) (N n₀ : ℕ) (τ ρ : Spacing) :
    ∀ᶠ j : ℕ in atTop, τ.val ≤ 1 → ρ.val ≤ 1 →
      ∀ r : Spacing, (j:ℝ)^(4*N+8) ≤ r.val → r.val ≤ (width m:ℝ)^j →
        Ready m j n₀ τ ρ r ∧
        (Scale m j r → exp (log (width m)/2*j) ≤ Layout.diameter (inner ρ) τ r) := by
  by_cases h₀ : τ.val ≤ 1
  · by_cases h₁ : ρ.val ≤ 1
    · have hu : (inner ρ).val ≤ 1 := by
        linarith only [inner_le ρ,h₁]
      filter_upwards [ready hm N n₀ h₀ h₁,size hm τ (inner ρ) hu]
        with j hj hs _ _ r hr he
      exact ⟨hj r hr he,hs r⟩
    exact .of_forall fun _ _ h => (h₁ h).elim
  exact .of_forall fun _ h => (h₀ h).elim

theorem previous {f : ℕ → ℕ → ℤ → Prop}
    (h : ∀ᶠ z in late l T, f z.1 z.2 (-(z.2:ℤ))) :
    ∀ᶠ z in late l T, f z.1 (z.2-1) (-(z.2:ℤ)+1) := by
  filter_upwards [earlier.eventually h,TreeJet.late_high.eventually (eventually_ge_atTop 1)]
    with z hz hj
  change 1 ≤ z.2 at hj
  rw [show -(z.2:ℤ)+1 = -((z.2-1:ℕ):ℤ) by omega]
  exact hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive
