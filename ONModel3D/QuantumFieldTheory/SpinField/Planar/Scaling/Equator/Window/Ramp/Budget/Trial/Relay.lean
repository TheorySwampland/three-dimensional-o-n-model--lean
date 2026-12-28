module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.ErrorMoment

/-! One live level of the magnetic trial. The input rates refer to
finite two-root graphs. The two even moments refer to the actual
exterior law. The output is a localized good-input comparison datum
for the prescribed retention rate and the enlarged current wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay

open MeasureTheory StatisticalMechanics LayerBridge.Surface
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open Plan.Scale

variable {ν μ η : State} {o : Site} {T J : Finset Site} {α C K N h x b : ℝ} {r l d s p : ℕ}

variable {A B H : ℝ}

/-- The complete trial preparation, conditional on the two finite-graph
upper estimates and the two even estimates on the chosen exterior law.
The lower first harmonic and all square-root transfer factors are internal. -/
theorem prepare (t : Level ν α C N h r x)
    (u : TrialThreshold α C (4 * C * K) N h) (hk : 1 ≤ K)
    (a : FreeReference ν μ (move o (box (wallRadius r N α h x))))
    (hd : neighborhood (move o (box (wallRadius r N α h x))) ⊆ T)
    (hj : neighborhood T \ T ⊆ J) (hη : Updates betaChi T η)
    (hw : FirstRate ν o (trialRadius r N α h x) (wallRadius r N α h x) K)
    (hs : FirstRate ν o (2 * radius r N x) (wallRadius r N α h x) K)
    (hH : 0 ≤ H) (hv : SecondRate ν o (trialRadius r N α h x) (wallRadius r N α h x) H)
    (hp : Even p) (hp' : p ≠ 0)
    (he : EvenBounds ν μ η o (trialRadius r N α h x) (wallRadius r N α h x) p A B) :
    Prepared ν μ η o T J α K N h x r
      (factor A B (16384 * C ^ 2) H ^ p * N ^ (-(epsilon α * h) / 4 * p)) := by
  have hl : 1 ≤ trialRadius r N α h x :=
    radius_pos t.inner t.large.le (t.start.trans t.order.1.le)
  have ht : trialRadius r N α h x ≤ wallRadius r N α h x := t.radii.2.1.le
  exact Prepared.of_moment t a (first_pos t.growth hl ht a)
    (hw.wired t u hk le_rfl a) (hs.wired t u hk (room_twice t) a) hd hj hη hp
    (factor_nonneg he.nonneg.1 he.nonneg.2 hH) (full_moment t.growth hl ht a hp hp'
      (hw.small t u hk le_rfl μ) hH (hv.actual μ ht) he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay
end
