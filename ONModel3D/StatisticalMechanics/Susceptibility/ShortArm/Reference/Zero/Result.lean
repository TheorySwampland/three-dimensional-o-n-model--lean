module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Reference.Zero.Cut
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Reference.Positive.Pair

/-! A zero-field periodic reference for a fixed box.
The period may increase arbitrarily after choosing the box. All coordinate pairs in the
same box obey the same bound, including the diagonal. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Reference.Zero

open Filter PhaseDiagram PhaseDiagram.Threshold PhaseDiagram.Decay.Radial
open LeeYang (mean)
open FixedCenter.Large.Response (tilt)

variable {N : ℕ+} {β : ℝ}

/-- The zero-field reference estimate at any summable temperature.
The axis of the vanishing field is arbitrary. -/
theorem decay (hN : 2 ≤ N.val) (hβ : 0 < β) (hs : β ∉ divergenceSet N) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ r : ℕ, ∀ᶠ L : Side in atTop,
      Set.InjOn (project L) (box (r + 2) : Set Site) ∧
      ∀ (a j : Fin N), ∀ x ∈ box r, ∀ y ∈ box r,
        mean (tilt β (project L) j 0) (fun σ => (σ (project L x)).val a * (σ (project L y)).val a)
          ≤ C * Real.exp (-(c * (rad (x - y) : ℝ))) := by
  obtain ⟨c,C,hc,hC,h⟩ := dot hN hβ hs
  refine ⟨c,C / N,hc,by positivity,fun r => ?_⟩
  have hbox : ∀ᶠ L : Side in atTop, ∀ x ∈ box r, ∀ y ∈ box r,
      spinTwoPoint (PhaseDiagram.torusState N β (project L)) (x - y) ≤
        C * Real.exp (-(c * (rad (x - y) : ℝ))) :=
    (eventually_all_finset _).mpr fun x _ =>
      (eventually_all_finset _).mpr fun y _ => h (x - y)
  filter_upwards [Kernel.eventually_injOn (box (r + 2)),hbox] with L hinj hL
  refine ⟨hinj,fun a j x hx y hy => ?_⟩
  rw [Positive.mean_eq,Kernel.periodic_zero,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (hL x hx y hy) (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Reference.Zero
