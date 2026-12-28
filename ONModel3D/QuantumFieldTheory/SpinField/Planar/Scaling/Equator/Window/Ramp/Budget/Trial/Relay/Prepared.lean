module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Wide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Tail

/-! Input to the posterior comparison with a specified current wall,
parent region, and a jointly measurable exceptional set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay

open MeasureTheory StatisticalMechanics LayerBridge.Surface
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open Plan.Scale

variable {ν μ η : State} {o : Site} {T J : Finset Site} {α C K N h x b : ℝ} {r l d s p : ℕ}

def predictor (μ : State) (o : Site) (r : ℕ) (N α h x : ℝ) :=
  signal betaChi μ (move o (box (wallRadius r N α h x)))
    (move o (box (trialRadius r N α h x)))

def rejected (ν μ : State) (o : Site) (T : Finset Site) (r : ℕ) (N α h x : ℝ) :=
  {σ | limit ν α N h r x < budget betaChi μ T (move o (box (wallRadius r N α h x)))
    (move o (box (trialRadius r N α h x))) (predictor μ o r N α h x) σ}

structure Prepared (ν μ η : State) (o : Site) (T J : Finset Site)
    (α K N h x : ℝ) (r : ℕ) (b : ℝ) : Prop where
  reference : Reference ν μ (move o (box (wallRadius r N α h x)))
  trial : Wired ν μ o (trialRadius r N α h x) (wallRadius r N α h x) K
  inner : Wired ν μ o (2 * radius r N x) (wallRadius r N α h x) K
  continuous : ∀ i, Continuous fun σ => predictor μ o r N α h x σ i
  bound : ∀ σ i, |predictor μ o r N α h x σ i| ≤ 1
  measurable : MeasurableSet (rejected ν μ o T r N α h x)
  on : ∀ σ τ : SpinConfiguration 2, (∀ i ∈ J, σ i = τ i) →
    (σ ∈ rejected ν μ o T r N α h x ↔ τ ∈ rejected ν μ o T r N α h x)
  rare : η.toMeasure.real (rejected ν μ o T r N α h x) ≤ b

theorem Prepared.weaken (a : Prepared ν μ η o T J α K N h x r b) {b' : ℝ} (hb : b ≤ b') :
    Prepared ν μ η o T J α K N h x r b' :=
  { a with rare := a.rare.trans hb }

theorem Prepared.of_moment (t : Level ν α C N h r x)
    (a : FreeReference ν μ (move o (box (wallRadius r N α h x))))
    (ht : 0 < harmonic betaChi μ (move o (box (wallRadius r N α h x)))
      (move o (box (trialRadius r N α h x))) 1)
    (hw : Wired ν μ o (trialRadius r N α h x) (wallRadius r N α h x) K)
    (hs : Wired ν μ o (2 * radius r N x) (wallRadius r N α h x) K)
    (hd : neighborhood (move o (box (wallRadius r N α h x))) ⊆ T)
    (hj : neighborhood T \ T ⊆ J) (hη : Updates betaChi T η)
    (hp : Even p) (hb : 0 ≤ b)
    (he : (∫ σ, error betaChi μ (move o (box (wallRadius r N α h x)))
      (move o (box (trialRadius r N α h x))) (predictor μ o r N α h x) σ ^ p ∂η.toMeasure) ≤
        (b * cost ν (trialRadius r N α h x) (wallRadius r N α h x)) ^ p) :
    Prepared ν μ η o T J α K N h x r (b ^ p * N ^ (-(epsilon α * h) / 4 * p)) := by
  have hl : move o (box (trialRadius r N α h x)) ⊆ move o (box (wallRadius r N α h x)) :=
    cube_inside o t.radii.2.1.le
  exact ⟨a.toReference, hw, hs, continuous_signal _ _ _ _, a.signal_le hl ht,
    budget_measurable _ _ _ _ _ _, budget_event_on _ _ hl hd hj _,
    exceptional t hη (continuous_signal _ _ _ _) hp hb he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay
end
