module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Region.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Pass.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Separate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! One separation constant for all sufficiently large cubes at a
fixed placement. The observed end has a diameter bound, the other
end may reach the boundary of the cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim

open Filter MeasureTheory Set
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot Arm.Slot.Step.Jump

namespace Region

theorem estimate {q : ℝ} (hq : 0 < q) :
    ∃ D c : ℝ, 0 ≤ D ∧ 0 ≤ c ∧
      ∀ s R : ℝ, 0 < s → D ≤ s → s ≤ R →
        ∀ (o : ℂ) (ω : Circle × ℂ) (X : Finset Sweep.Site),
          ∀ᶠ n in atTop, Bound q s R c o ω X n := by
  have hp : 0 < q*ρ/16000 := by unfold ρ; positivity
  obtain ⟨D,c,hD,hc,h⟩ := Separate.strong hp
  refine ⟨D,c,hD,hc,?_⟩
  intro s R hs hDs hR o ω X
  filter_upwards [Plane.Limit.eventually_layer X,Pass.margin R X] with n hn hn'
  intro A B Y ha hb hy haY hbY hball hsep
  have hgap : 0 < gap q s/1000 := by unfold gap ρ; positivity
  refine h n R s hDs hR A B Y (ha.trans hn) hb hy ?_ haY hbY ?_ ?_
    (fun x hx => hn' _ (ha hx))
  · refine Finset.disjoint_left.mpr fun i hi hj => ?_
    have ht := hsep i hi i hj
    rw [sub_self,norm_zero] at ht
    exact hgap.not_ge ht
  · intro x hx y hy i
    refine (Pass.upper (ω := ω) i).trans ?_
    have ht := norm_sub_le_norm_sub_add_norm_sub (position ω x) o (position ω y)
    rw [norm_sub_rev o] at ht
    linarith only [ht,hball x hx,hball y hy,hs,hR]
  intro x hx y hy
  obtain ⟨i,hi⟩ := Pass.lower (hsep x hx y hy)
  refine ⟨i,?_⟩
  unfold gap at hi
  linarith only [hi]

end Region

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim
end
