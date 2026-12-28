module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Threshold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Lower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Moment

/-! Use the measured axial amplitudes at one live level. The coefficient
bound and the full-window error both refer to the same auxiliary wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay

open MeasureTheory StatisticalMechanics LayerBridge.Surface
open NonGaussian (betaChi)
open Plan.Scale
open Substitute (Prior divergence bitCost)

variable {ν μ : State} {o : Site} {α C K N h x : ℝ} {r s l d : ℕ}

/-- Pointwise bound from the one-leg wired estimate. The two inputs
are the original lattice radii, so the outer normalization cancels. -/
def Wired (ν μ : State) (o : Site) (s d : ℕ) (K : ℝ) : Prop :=
  ∀ y i, |wire betaChi μ (move o (box d)) (move o (box s)) y i| ≤ K * leg ν d / leg ν s

theorem cube_inside (o : Site) (hs : s ≤ d) : move o (box s) ⊆ move o (box d) :=
  Prediction.move_inside (by rw [Prediction.gap_self, zero_add]; exact hs)

theorem Wired.ratio (t : Level ν α C N h r x) (u : TrialThreshold α C K N h)
    (hk : 1 ≤ K) (hμ : Reference ν μ (move o (box (wallRadius r N α h x))))
    (hw : Wired ν μ o (trialRadius r N α h x) (wallRadius r N α h x) K) :
    let b := K * leg ν (wallRadius r N α h x) / leg ν (radius r N x)
    let c := coefficient betaChi (move o (box (wallRadius r N α h x)))
      (offset o (trialRadius r N α h x)) (trialWeight ν r N α h x)
    0 < c ∧ (b / c) ^ 2 ≤ (K / (128 * C)⁻¹) ^ 2 * N ^ (-sigma α h / 4) := by
  intro b c
  have hl : 1 ≤ trialRadius r N α h x :=
    radius_pos t.inner t.large.le (t.start.trans t.order.1.le)
  have hd : trialRadius r N α h x ≤ wallRadius r N α h x := t.radii.2.1.le
  have hs := cube_inside o hd
  have hK := zero_lt_one.trans_le hk
  have hm := coefficient_lower t.growth hl hd (hμ.pair _ ((offset_subset o _).trans hs))
    (hμ.inside _ hs).window hK.le (fun y => hw y 0)
    (omega_pos t.pos α h) (u.cutoff t hk)
  have hC := t.growth.constant_pos
  have hω := omega_pos t.pos α h
  have hw' := leg_pos t.growth.free (wallRadius r N α h x)
  have hl' := leg_pos t.growth.free (trialRadius r N α h x)
  have hs' := leg_pos t.growth.free (radius r N x)
  exact ⟨lt_of_lt_of_le (by positivity) hm, t.coefficient hK (by positivity)
    (by unfold b; positivity) le_rfl hm⟩

variable {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [SecondCountableTopology Z] {ρ : Measure Z} [IsFiniteMeasure ρ]
  {A T : Finset Site} {g : SpinConfiguration 2 → Fin 2 → ℝ}
  {σ : Z → SpinConfiguration 2} {m : Z → Fin 2 → ℝ} {k : Z → Pattern 2 A → ℝ}

/-- A step on the actual lattice with the prescribed retention probability.
The reference is used only inside the auxiliary wall. Old observations enter
through the variation and trial-mean perturbations on good inputs. -/
theorem compare_level (t : Level ν α C N h r x) (u : TrialThreshold α C K N h) (hk : 1 ≤ K)
    (hμ : Reference ν μ (move o (box (wallRadius r N α h x))))
    (hA : A ⊆ move o (box (radius r N x))) (hT : move o (box (wallRadius r N α h x)) ⊆ T)
    (hw : Wired ν μ o (trialRadius r N α h x) (wallRadius r N α h x) K)
    (hs : Wired ν μ o (radius r N x) (wallRadius r N α h x) K)
    (hg : ∀ i, Continuous fun τ => g τ i) (hg' : ∀ τ i, |g τ i| ≤ 1)
    (hσ : Continuous σ) (hcont : Continuous k.uncurry) (hk' : ∀ z y, 0 < k z y)
    (hm : ∀ i, Continuous fun z => m z i) (hm' : ∀ z i, |m z i| ≤ 1 / 4)
    (he : ∀ᵐ z ∂ρ, budget betaChi μ T (move o (box (wallRadius r N α h x)))
      (move o (box (trialRadius r N α h x))) g (σ z) ≤ limit ν α N h r x)
    (hv : ∀ᵐ z ∂ρ, (∫ y, |k z y - channel betaChi μ T A (σ z) y| ∂base μ A) ≤
      N ^ (-(margin α / 8)))
    (ht : ∀ᵐ z ∂ρ, ∀ i, (m z i - bare betaChi T (offset o (trialRadius r N α h x))
      (trialWeight ν r N α h x) (σ z) i) ^ 2 ≤ N ^ (-(margin α / 8))) (P Q' : Prior ρ) :
    let p := keep α h (Q ν r N) (D ν r N) N x
    divergence (base μ A) (P.out k) (Q'.out k) ≤
      (1 - p) * bitCost (P.mean m) (Q'.mean m) + p * divergence ρ P.d Q'.d := by
  have hl : radius r N x ≤ trialRadius r N α h x := t.radii.1.le
  have hd : trialRadius r N α h x ≤ wallRadius r N α h x := t.radii.2.1.le
  have hF := offset_subset o (trialRadius r N α h x)
  obtain ⟨hc,hb⟩ := Wired.ratio t u hk hμ hw
  obtain ⟨h₁,h₂⟩ := u.restore t hb
  exact compare_priors hμ.inside (hA.trans (cube_inside o hl)) (cube_inside o hd) hT hF
    (hμ.centered _ (hF.trans (cube_inside o hd)) _) hg hg'
    (fun y i => (hw y i).trans (u.bound t hk))
    (wire_bound hμ.inside hA (cube_inside o (hl.trans hd)) hs)
    hc hσ hcont hk' hm hm' he hv ht h₁ h₂ P Q'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay
end
