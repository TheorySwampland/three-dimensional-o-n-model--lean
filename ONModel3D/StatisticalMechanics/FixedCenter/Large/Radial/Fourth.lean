module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Quadratic
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Tower
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Mean

/-! The gap of the second moments of one spin dominates the fourth power of its
mean for all couplings and fields, uniform-phase-diagram/arm/radial.md, lines
104–112. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial

open MeasureTheory LeeYang PhaseDiagram
open LayerBridge.Capacity (mean_mono sq_mean_le)

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {a b : Fin N}
  {u v : E → I} {J : E → ℝ} {h : I → ℝ}

theorem mean_pow_four_le (hab : a ≠ b) (hJ : ∀ e, 0 ≤ J e) (hh : ∀ i, 0 ≤ h i) (i : I) :
    mean (Plane.energy a u v J h 0) (fun σ : I → Spin N => (σ i).val a) ^ 4 ≤
      mean (Plane.energy a u v J h 0) fun σ => (σ i).val a ^ 2 - (σ i).val b ^ 2 := by
  let H := Plane.energy a u v J h (0 : (I → Spin N) → ℝ)
  have hH : Continuous H := Plane.continuous_energy continuous_const
  let m (σ : I → Spin N) := Plane.magnet a b u v J h σ i
  have hv (l : Fin N) : Continuous fun σ : I → Spin N => (σ i).val l :=
    (EuclideanSpace.proj (𝕜 := ℝ) l).continuous.comp
      (continuous_subtypeVal.comp (continuous_apply i))
  have hr : Continuous fun σ : I → Spin N => Plane.radius a b (σ i) :=
    (Plane.continuous_radius a b).comp (continuous_apply i)
  have hm : Continuous m := hr.mul (Plane.continuous_bracket
    (F := fun _ x => XY.re (x i)) ((Plane.continuous_re i).comp continuous_snd))
  have h1 : mean H m = mean H fun σ => (σ i).val a := by
    rw [← Plane.mean_bracket (U := 0) hab (fun _ _ => rfl) continuous_const (hv a)]
    refine congrArg (mean H) (funext fun σ => ?_)
    simp only [Plane.place_first, m, Plane.magnet]
    exact (Plane.bracket_const_mul _ _).symm
  have h2 : mean H (fun σ => Plane.split a b u v J h σ i i) =
      mean H fun σ => (σ i).val a ^ 2 - (σ i).val b ^ 2 := by
    refine Eq.trans (congrArg (mean H) (funext fun σ => ?_))
      (Plane.mean_bracket (U := 0) hab (fun _ _ => rfl) continuous_const
        (((hv a).pow 2).sub ((hv b).pow 2)))
    rw [Plane.split, ← Plane.bracket_const_mul]
    refine congrArg _ (funext fun x => ?_)
    change _ = (Plane.place hab σ x i).val a ^ 2 - (Plane.place hab σ x i).val b ^ 2
    rw [Plane.place_first, Plane.place_second, XY.real_mul]
    ring
  have hs : Continuous fun σ : I → Spin N => Plane.split a b u v J h σ i i :=
    (hr.mul hr).mul (Plane.continuous_bracket
      (F := fun _ x => XY.re (x i * x i)) ((Plane.continuous_re_mul i i).comp continuous_snd))
  change mean H _ ^ 4 ≤ mean H _
  rw [← h1, ← h2]
  calc
    mean H m ^ 4 = (mean H m ^ 2) ^ 2 := by ring
    _ ≤ (mean H fun σ => m σ ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) (sq_mean_le hH hm) 2
    _ ≤ mean H fun σ => (m σ ^ 2) ^ 2 := sq_mean_le hH (hm.pow 2)
    _ ≤ _ := mean_mono hH ((hm.pow 2).pow 2) hs fun σ => by
      rw [← pow_mul]
      exact Plane.magnet_pow_four_le_split hJ hh σ i


end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial
end
