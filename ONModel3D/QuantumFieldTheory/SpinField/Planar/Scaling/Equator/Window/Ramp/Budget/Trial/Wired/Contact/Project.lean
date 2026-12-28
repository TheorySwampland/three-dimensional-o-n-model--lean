module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact.Escape
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact.Lift

/-! Project a physical arrival in the positive-field graph. The
strict prefix contains neither the field vertex nor the double label,
so field deletion gives a one-sided comparison at that same cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact

open MeasureTheory NonGaussian.Bridge Thermal.Length.Arrival Thermal.Length.Weak
open Thermal.Ring.Patch (fixed)
open Chain.Signed (environment)
open scoped ENNReal

variable {V E : Type} (H : Finset V) (x : V)

private abbrev Proper (H : Finset V) (x : V) :=
  {p : Entry (stop x H) // p.val.2 ≠ none ∧ p.val.2 ≠ some x}

private def strip (w : List (Option V)) : List V :=
  w.map (fun y => y.getD x)

private theorem map_strip (p : Proper H x) :
    (strip x p.val.val.1).map some = p.val.val.1 := by
  rw [strip, List.map_map, ← List.map_id p.val.val.1]
  conv_lhs => rw [List.map_id]
  refine List.map_congr_left ?_
  rintro (_ | i) hi
  · exact (p.val.property.2.1 _ hi (stop_ghost H x)).elim
  rfl

private theorem endpoint (p : Proper H x) :
    some (p.val.val.2.getD x) = p.val.val.2 := by
  have h := p.property.1
  cases e : p.val.val.2
  · exact (h e).elim
  rfl

private def physical (p : Proper H x) : Entry (· ∈ H) := by
  refine ⟨(strip x p.val.val.1,p.val.val.2.getD x),?_,?_,fun _ _ => trivial⟩
  · have he := p.val.property.1
    rw [← endpoint H x p] at he
    exact Or.resolve_left he (fun h => p.property.2 ((endpoint H x p).symm.trans (congrArg some h)))
  · intro y hy hm
    have hi : some y ∈ p.val.val.1 := by
      rw [← map_strip H x p]
      exact List.mem_map.mpr ⟨y,hy,rfl⟩
    exact p.val.property.2.1 _ hi (stop_mem H x hm)

private theorem physical_injective : Function.Injective (physical H x) := by
  intro p q he
  refine Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))
  · rw [← map_strip H x p, ← map_strip H x q]
    exact congrArg (fun i : Entry (· ∈ H) => i.val.1.map some) he
  rw [← endpoint H x p, ← endpoint H x q]
  exact congrArg (fun i : Entry (· ∈ H) => some i.val.2) he

variable [Fintype V] [Fintype E] [DecidableEq V] (g : NonGaussian.Bridge.Graph V E)
  (S W : Finset V) (v : V) {t : ℝ}

def wallArm (j : Option V) (q : Option V → ℝ) : ℝ≥0∞ :=
  if j ≠ none ∧ j ≠ some x then
    ENNReal.ofReal (fixed (environment g (q ∘ some)) (j.getD x) W)
  else 0

theorem measurable_wallArm (j : Option V) : Measurable (wallArm x g W j) := by
  unfold wallArm
  by_cases hj : j ≠ none ∧ j ≠ some x
  · simp only [ite_eq_left hj]
    exact ((arm_continuous g W (j.getD x)).comp
      (continuous_pi (fun i => continuous_apply (some i)))).measurable.ennreal_ofReal
  simp only [ite_eq_right hj]
  exact measurable_const

theorem project (ht : 0 ≤ t) :
    enter (ghost g S ht) 1 (some v) (stop x H) (wallArm x g W) ≤ escape g H W v := by
  let G := ghost g S ht
  let b (p : Entry (stop x H)) := arrival G 1 (some v) p.val.2 p.val.1
    (fun h => wallArm x g W p.val.2 (h 0))
  have hs : (∑' p : Proper H x, b p.val) = ∑' p, b p := by
    refine tsum_subtype_eq_of_support_subset (f := b)
      (s := {p : Entry (stop x H) | p.val.2 ≠ none ∧ p.val.2 ≠ some x}) fun p hp => ?_
    by_contra hn
    apply hp
    change ¬(p.val.2 ≠ none ∧ p.val.2 ≠ some x) at hn
    simp [b,arrival,wallArm,hn,run_zero]
  change (∑' p, b p) ≤ _
  rw [← hs, escape, enter]
  refine le_trans ?_ (tsum_comp_le_tsum_of_injective (physical_injective H x) _)
  refine tsum_le_tsum fun p => ?_
  let F (q : V → ℝ) := ENNReal.ofReal (fixed (environment g q) (p.val.val.2.getD x) W)
  have hm : Measurable (fun q : Option V → ℝ => F (q ∘ some)) :=
    ((arm_continuous g W (p.val.val.2.getD x)).comp
      (continuous_pi (fun i => continuous_apply (some i)))).measurable.ennreal_ofReal
  have hd (i) (hi : i ∈ p.val.val.1) : erase i = 1 := by
    cases i with
    | none => exact (p.val.property.2.1 _ hi (stop_ghost H x)).elim
    | some => rfl
  refine le_trans ?_ (lift_arrival g S ht F v (p.val.val.2.getD x) (strip x p.val.val.1)).le
  rw [map_strip H x p, endpoint H x p]
  refine le_trans ?_ (arrival_delete G erase_nonneg erase_le _ _ hd hm)
  refine arrival_mono G zero_le_one ?_
  intro l _ _ _
  have hu : ((erase : Option V → ℝ) * l 0) ∘ some = l 0 ∘ some := by
    funext y
    simp [erase]
  rw [wallArm,ite_eq_left p.property,hu]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact
end
