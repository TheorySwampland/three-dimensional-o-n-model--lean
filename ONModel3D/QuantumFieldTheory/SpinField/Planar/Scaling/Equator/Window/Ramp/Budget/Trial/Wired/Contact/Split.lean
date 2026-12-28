module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact.Return
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Choose.Mono

/-! The direct field term integrates to a magnetization. The other
arm starts at the first contact and is tested against a physical
wall with the original field removed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact

open MeasureTheory NonGaussian.Bridge Thermal.Length.Arrival Thermal.Length.Weak
open Thermal.Ring.Patch (fixed magnet field)
open Chain.Signed (environment)
open scoped ENNReal

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  (g : NonGaussian.Bridge.Graph V E) (S H U W : Finset V) (x v : V) {t : ℝ}

private theorem physical_mono (ht : 0 ≤ t) (hS : S ⊆ H)
    {F P : Option V → (Option V → ℝ) → ℝ≥0∞}
    (he : ∀ i, stop x H (some i) → ∀ q, 0 ≤ q → q ≤ 1 →
      (∀ y, stop x H y → q y = 1) → F (some i) q ≤ P (some i) q) :
    enter (ghost g S ht) 1 (some v) (stop x H) F ≤
      enter (ghost g S ht) 1 (some v) (stop x H) P := by
  refine tsum_le_tsum fun p => ?_
  cases hj : p.val.2 with
  | none =>
    rw [Choose.no_jump _ _ (Option.some_ne_none v) ?_]
    · exact zero_le
    rintro (_|i) hi
    · exact (p.property.2.1 _ hi (stop_ghost H x)).elim
    have hu : i ∉ S := fun h => p.property.2.1 _ hi (stop_mem H x (hS h))
    rw [ghost_last, field, ite_eq_right hu, zero_div]
  | some i =>
    have hm := p.property.1
    rw [hj] at hm
    refine arrival_mono _ zero_le_one fun l hq hu hv => he i hm _ hq hu ?_
    exact fun y hy => hv y (fun h => p.property.2.1 _ h hy)

theorem split (ht : 0 ≤ t) (hS : S ⊆ H) (hx : x ∉ U)
    (hw : W ⊆ U) (h : H ⊆ U \ W)
    (hcut : ∀ e, (g.left e ∈ U ∧ g.right e ∈ U) ∨ (g.left e ∉ U \ W ∧ g.right e ∉ U \ W)) :
    remainder g S H x v ht ≤
      ENNReal.ofReal (Pair.moment g U x) * (ENNReal.ofReal (fixed g v S) + escape g H W v) := by
  let G := ghost g S ht
  let F (j : Option V) (q : Option V → ℝ) := ENNReal.ofReal (response G q j none)
  have hf (j) : Measurable (F j) := (continuous_response ..).measurable.ennreal_ofReal
  have hm : enter G 1 (some v) (stop x H) F ≤ ENNReal.ofReal (fixed g v S) := by
    have h' := terminal_visit G zero_le_one (some v) (stop_ghost H x)
    rw [visit_self _ zero_le_one, response_ghost] at h'
    exact h'.trans_le (ENNReal.ofReal_le_ofReal (magnet_le_fixed g S v ht))
  refine le_trans ?_ (mul_le_mul_right (add_le_add hm (project H x g S W v ht)) _)
  rw [← enter_add G hf (measurable_wallArm x g W),
    ← enter_mul G _ (F := fun j r => F j r + wallArm x g W j r) (fun j => (hf j).add (measurable_wallArm x g W j))]
  refine physical_mono g S H x v ht hS ?_
  intro j hj q hq hu hi
  by_cases he : j = x
  · simp [he]
  have hd (i) (hi' : i ∈ H) : q (some i) = 1 := hi _ (stop_mem H x hi')
  have hn : q none = 1 := hi _ (stop_ghost H x)
  have hj' : j ∈ H := Or.resolve_left hj he
  have hp : 0 ≤ magnet (environment g (q ∘ some)) j S t := by
    rw [← response_ghost _ _ ht]
    exact response_nonneg ..
  have hh := ENNReal.ofReal_le_ofReal (Return.sharp g S H U W x j ht hS hx hj' hw h hcut
    hq hu hn (hi _ (stop_root H x)) hd)
  rw [ENNReal.ofReal_mul (show 0 ≤ Pair.moment g U x from four_nonneg ..),
    ENNReal.ofReal_add hp (fixed_nonneg ..)] at hh
  have he' : some j ≠ some x := fun e => he (Option.some.inj e)
  unfold F G
  rw [ite_eq_right he', wallArm, ite_eq_left (And.intro (Option.some_ne_none j) he'),
    response_at_entrance g S ht hn (hd j hj') (fun i hi' => hd i (hS hi'))]
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact
