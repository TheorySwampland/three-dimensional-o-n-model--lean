module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Replacement.Box
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Physical

/-!
# Local insertions with a vanishing physical size

One insertion is a sequence of lattice observables at the origin. Its
support shrinks in physical units and its prediction from a cube of any
fixed physical radius stays bounded. An insertion is negligible if these
predictions vanish. Spins, bond currents, fixed local tensors and
magnetic pairs of intermediate length all have this form.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Compact

open Critical Filter MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction
open scoped Topology

/-- A local insertion along a sequence of spacings, in physical units. -/
structure Tame (a : ℕ → Spacing) (X : ℕ → Observable) : Prop where
  bounded : ∀ k, IsBoundedObservable (X k)
  support : ∃ r : ℕ → ℕ, Tendsto (fun k => (a k).val * (r k : ℝ)) atTop (𝓝 0) ∧
    ∀ k, DependsOn (X k) (box (r k) : Set Site)
  prediction : ∀ (ρ : ℝ) (p : ℕ → ℕ), 0 < ρ →
    Tendsto (fun k => (a k).val * (p k : ℝ)) atTop (𝓝 ρ) →
      ∃ E : ℝ, ∀ᶠ k in atTop, prediction (X k) (p k) ≤ E

/-- An insertion which is invisible from every fixed physical radius. -/
structure Negligible (a : ℕ → Spacing) (X : ℕ → Observable) : Prop extends Tame a X where
  vanish : ∀ (ρ : ℝ) (p : ℕ → ℕ), 0 < ρ →
    Tendsto (fun k => (a k).val * (p k : ℝ)) atTop (𝓝 ρ) →
      Tendsto (fun k => Stress.Fixed.prediction (X k) (p k)) atTop (𝓝 0)

variable {a : ℕ → Spacing} {X Y : ℕ → Observable}

/-- Beyond every fixed physical radius the support is contained in the cube. -/
theorem Tame.supported (hX : Tame a X) {ρ : ℝ} {p : ℕ → ℕ} (hρ : 0 < ρ)
    (hp : Tendsto (fun k => (a k).val * (p k : ℝ)) atTop (𝓝 ρ)) :
    ∀ᶠ k in atTop, DependsOn (X k) (box (p k) : Set Site) := by
  obtain ⟨r, hr, hs⟩ := hX.support
  filter_upwards [hr.eventually_lt hp hρ] with k hk
  exact dependsOn_box_mono (Nat.cast_le.mp (le_of_mul_le_mul_left hk.le (a k).property)) (hs k)

/-- It suffices to bound the difference by a sequence which vanishes. -/
theorem Negligible.of_vanish (hX : ∀ k, IsBoundedObservable (X k))
    (hs : ∃ r : ℕ → ℕ, Tendsto (fun k => (a k).val * (r k : ℝ)) atTop (𝓝 0) ∧
      ∀ k, DependsOn (X k) (box (r k) : Set Site))
    (hv : ∀ (ρ : ℝ) (p : ℕ → ℕ), 0 < ρ →
      Tendsto (fun k => (a k).val * (p k : ℝ)) atTop (𝓝 ρ) →
        Tendsto (fun k => prediction (X k) (p k)) atTop (𝓝 0)) : Negligible a X where
  bounded := hX
  support := hs
  prediction ρ p hρ hp := ⟨1, (hv ρ p hρ hp).eventually_le_const one_pos⟩
  vanish := hv

theorem Tame.smul (hX : Tame a X) (c : ℝ) : Tame a (fun k => c • X k) where
  bounded k := (hX.bounded k).smul c
  support := by
    obtain ⟨r, hr, hs⟩ := hX.support
    refine ⟨r, hr, fun k σ τ h => ?_⟩
    simp only [Pi.smul_apply, hs k h]
  prediction ρ p hρ hp := by
    obtain ⟨E, hE⟩ := hX.prediction ρ p hρ hp
    refine ⟨|c| * E, hE.mono fun k hk => ?_⟩
    rw [prediction_smul]
    exact mul_le_mul_of_nonneg_left hk (abs_nonneg c)

private theorem shrinks {r q : ℕ → ℕ}
    (hr : Tendsto (fun k => (a k).val * (r k : ℝ)) atTop (𝓝 0))
    (hq : Tendsto (fun k => (a k).val * (q k : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun k => (a k).val * ((max (r k) (q k) : ℕ) : ℝ)) atTop (𝓝 0) := by
  have h := hr.max hq
  rw [max_self] at h
  refine h.congr fun k => ?_
  rw [Nat.cast_max, mul_max_of_nonneg _ _ (a k).property.le]

theorem Tame.add (hX : Tame a X) (hY : Tame a Y) : Tame a (fun k => X k + Y k) where
  bounded k := (hX.bounded k).add (hY.bounded k)
  support := by
    obtain ⟨r, hr, hs⟩ := hX.support
    obtain ⟨q, hq, ht⟩ := hY.support
    refine ⟨fun k => max (r k) (q k), shrinks hr hq, fun k σ τ h => ?_⟩
    simp only [Pi.add_apply, dependsOn_box_mono (le_max_left (r k) (q k)) (hs k) h,
      dependsOn_box_mono (le_max_right (r k) (q k)) (ht k) h]
  prediction ρ p hρ hp := by
    obtain ⟨E, hE⟩ := hX.prediction ρ p hρ hp
    obtain ⟨F, hF⟩ := hY.prediction ρ p hρ hp
    refine ⟨E + F, ?_⟩
    filter_upwards [hE, hF] with k hk hk'
    exact (prediction_add_le (hX.bounded k) (hY.bounded k) (p k)).trans (add_le_add hk hk')

theorem Tame.sub (hX : Tame a X) (hY : Tame a Y) : Tame a (fun k => X k - Y k) := by
  simpa only [sub_eq_add_neg, neg_one_smul] using hX.add (hY.smul (-1))

theorem Tame.zero (a : ℕ → Spacing) : Tame a (fun _ => 0) where
  bounded _ := ⟨measurable_const, 0, fun _ => by simp⟩
  support := ⟨fun _ => 0, by simp, fun _ _ _ _ => rfl⟩
  prediction _ p _ _ := ⟨0, .of_forall fun k => by
    have h := prediction_smul 0 (0 : Observable) (p k)
    rw [smul_zero, abs_zero, zero_mul] at h
    exact h.le⟩

theorem Tame.sum {ι : Type*} (s : Finset ι) {Z : ι → ℕ → Observable}
    (hZ : ∀ i ∈ s, Tame a (Z i)) : Tame a (fun k => ∑ i ∈ s, Z i k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using Tame.zero a
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hZ i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hZ j (Finset.mem_insert_of_mem hj))

theorem Negligible.smul (hX : Negligible a X) (c : ℝ) : Negligible a (fun k => c • X k) :=
  { hX.toTame.smul c with
    vanish := fun ρ p hρ hp => by
      have h := (hX.vanish ρ p hρ hp).const_mul |c|
      rw [mul_zero] at h
      exact h.congr fun k => (prediction_smul c (X k) (p k)).symm }

theorem Negligible.add (hX : Negligible a X) (hY : Negligible a Y) :
    Negligible a (fun k => X k + Y k) :=
  { hX.toTame.add hY.toTame with
    vanish := fun ρ p hρ hp => by
      have h := (hX.vanish ρ p hρ hp).add (hY.vanish ρ p hρ hp)
      rw [add_zero] at h
      exact squeeze_zero (fun k => prediction_nonneg _ _)
        (fun k => prediction_add_le (hX.bounded k) (hY.bounded k) (p k)) h }

/-- An insertion close to a tame one is tame. -/
theorem Tame.of_sub (hY : Tame a Y) (h : Negligible a (fun k => X k - Y k)) : Tame a X := by
  simpa only [sub_add_cancel] using h.toTame.add hY

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Compact
end
