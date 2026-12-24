module

public import ONModel3D.StatisticalMechanics.Stiffness.Local.Score
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Twist
import ONModel3D.StatisticalMechanics.Stiffness.Color.Region
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The rotation of one spin in the plane of the two axes. The rotations at one
site form a group, and they are local rotations of the spins of a Gibbs state.
The change of the energy is linear in the neighbours of the site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk

open MeasureTheory
open Color
open Mark (Axes)
open Local (p_swirl q_swirl)
open Directional (adjacent)
open PhaseDiagram (rotatePoint)
open scoped InnerProductSpace

variable {N : ℕ+} {E : Axes N} {x y : Site} {s t : ℝ} {w : Spin N} {η σ : SpinConfiguration N}

theorem base_swirl (E : Axes N) (t : ℝ) (w : Spin N) :
    E.base (swirl E t w).val = E.base w.val := E.base_join _ _ _

theorem swirl_add (E : Axes N) (s t : ℝ) (w : Spin N) :
    swirl E s (swirl E t w) = swirl E (s + t) w := by
  refine E.ext_spin ?_ ?_ ?_
  · rw [base_swirl, base_swirl, base_swirl]
  · rw [p_swirl, p_swirl, q_swirl, p_swirl, Real.cos_add, Real.sin_add]
    ring
  · rw [q_swirl, p_swirl, q_swirl, q_swirl, Real.cos_add, Real.sin_add]
    ring

theorem swirl_zero (E : Axes N) (w : Spin N) : swirl E 0 w = w :=
  E.ext_spin (base_swirl _ _ _) (by simp [p_swirl]) (by simp [q_swirl])

theorem swirlAt_self (E : Axes N) (x : Site) (t : ℝ) (η : SpinConfiguration N) :
    swirlAt E x t η x = swirl E t (η x) := Function.update_self _ _ _

theorem swirlAt_of_ne (h : y ≠ x) (t : ℝ) (η : SpinConfiguration N) :
    swirlAt E x t η y = η y := Function.update_of_ne h _ _

theorem swirlAt_add (E : Axes N) (x : Site) (s t : ℝ) (η : SpinConfiguration N) :
    swirlAt E x s (swirlAt E x t η) = swirlAt E x (s + t) η := by
  rw [swirlAt, swirlAt_self, swirl_add, swirlAt, Function.update_idem]
  rfl

theorem swirlAt_neg (E : Axes N) (x : Site) (t : ℝ) (η : SpinConfiguration N) :
    swirlAt E x (-t) (swirlAt E x t η) = η := by
  rw [swirlAt_add, neg_add_cancel, Local.swirlAt_zero]

theorem swirlAt_neg' (E : Axes N) (x : Site) (t : ℝ) (η : SpinConfiguration N) :
    swirlAt E x t (swirlAt E x (-t) η) = η := by
  rw [swirlAt_add, add_neg_cancel, Local.swirlAt_zero]

theorem continuous_swirl (E : Axes N) : Continuous fun p : ℝ × Spin N => swirl E p.1 p.2 := by
  have hv : Continuous fun p : ℝ × Spin N => p.2.val := continuous_subtypeVal.comp continuous_snd
  have hp : Continuous fun p : ℝ × Spin N => ⟪E.p, p.2.val⟫_ℝ := continuous_const.inner hv
  have hq : Continuous fun p : ℝ × Spin N => ⟪E.q, p.2.val⟫_ℝ := continuous_const.inner hv
  have hc : Continuous fun p : ℝ × Spin N => Real.cos p.1 := Real.continuous_cos.comp continuous_fst
  have hs : Continuous fun p : ℝ × Spin N => Real.sin p.1 := Real.continuous_sin.comp continuous_fst
  refine Continuous.subtype_mk ?_ _
  unfold Axes.join
  exact ((E.continuous_base.comp hv).add (((hp.mul hc).sub (hq.mul hs)).smul continuous_const)).add
    (((hp.mul hs).add (hq.mul hc)).smul continuous_const)

theorem continuous_swirlAt (E : Axes N) (x : Site) :
    Continuous fun p : ℝ × SpinConfiguration N => swirlAt E x p.1 p.2 := by
  refine continuous_pi fun y => ?_
  by_cases h : y = x
  · subst h
    simp only [swirlAt_self]
    have h1 : Continuous fun p : ℝ × SpinConfiguration N => (p.1, p.2 y) :=
      continuous_fst.prodMk ((continuous_apply y).comp continuous_snd)
    have h2 := (continuous_swirl E).comp h1
    exact h2
  · simp only [swirlAt_of_ne h]
    exact (continuous_apply y).comp continuous_snd

theorem measurable_swirlAt (E : Axes N) (x : Site) (t : ℝ) :
    Measurable fun η : SpinConfiguration N => swirlAt E x t η := by
  have h := (continuous_swirlAt E x).measurable
  have h1 : Measurable fun η : SpinConfiguration N => ((t, η) : ℝ × SpinConfiguration N) :=
    measurable_const.prodMk measurable_id
  have h2 := h.comp h1
  exact h2

/-- The rotation in the plane of the axes. -/
def turn (E : Axes N) (t : ℝ) : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N :=
  LinearIsometry.toLinearIsometryEquiv
    { toFun := fun v => E.join v (⟪E.p, v⟫_ℝ * Real.cos t - ⟪E.q, v⟫_ℝ * Real.sin t)
        (⟪E.p, v⟫_ℝ * Real.sin t + ⟪E.q, v⟫_ℝ * Real.cos t)
      map_add' := fun v w => by
        simp only [Axes.join, Axes.base, inner_add_right]
        module
      map_smul' := fun c v => by
        simp only [Axes.join, Axes.base, real_inner_smul_right, RingHom.id_apply]
        module
      norm_map' := fun v => by
        change ‖E.join v _ _‖ = _
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), E.norm_sq_join, E.norm_sq_eq v,
          E.radius_sq]
        linear_combination (⟪E.p, v⟫_ℝ ^ 2 + ⟪E.q, v⟫_ℝ ^ 2) * Real.cos_sq_add_sin_sq t } rfl

theorem rotatePoint_turn (E : Axes N) (t : ℝ) (w : Spin N) :
    rotatePoint (turn E t) w = swirl E t w := rfl

/-- The rotation at one site as a local rotation of all spins. -/
theorem twist_turn (E : Axes N) (x : Site) (t : ℝ) (σ : SpinConfiguration N) :
    PhaseDiagram.Infrared.twist (fun y => if y = x then turn E t else LinearIsometryEquiv.refl ℝ _) σ =
      swirlAt E x t σ := by
  funext y
  by_cases h : y = x
  · subst h
    rw [swirlAt_self, PhaseDiagram.Infrared.twist, ite_eq_left rfl]
    rfl
  · rw [swirlAt_of_ne h, PhaseDiagram.Infrared.twist, ite_eq_right h]
    rfl

/-- The energy of the bonds at one site. -/
theorem energy_site (x : Site) (σ : SpinConfiguration N) :
    PhaseDiagram.Pressure.energy N (incidentBonds {x}) σ =
      ∑ y ∈ adjacent x, ⟪(σ x).val, (σ y).val⟫_ℝ := by
  have h := sum_incident {x} (g := fun y z => ⟪(σ y).val, (σ z).val⟫_ℝ)
    fun y z => real_inner_comm _ _
  have h1 : (adjacent x).filter (· ∈ ({x} : Finset Site)) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun y hy h => Directional.not_adjacent x
      (Finset.mem_singleton.mp h ▸ hy)
  have h2 : adjacent x \ {x} = adjacent x := by
    rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem (Directional.not_adjacent x)]
  rw [Finset.sum_singleton, Finset.sum_singleton, h1, h2, Finset.sum_empty, zero_div, zero_add] at h
  rw [PhaseDiagram.Pressure.energy_apply]
  exact h

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk
end
