module

public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Marginal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Marginal logarithmic oscillations in os/vector/patch.md, line 56.
Integration over the unobserved angles preserves the log chord bound,
so two positive angular densities give a unit test on the observed set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch

open MeasureTheory PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude (put)

variable {B D : Finset Site} {β L : ℝ}

def LogChord (L : ℝ) (p : C(↥D → Circle,ℝ)) : Prop :=
  ∀ (i : ↥D) (z w : ↥D → Circle), (∀ j, j ≠ i → z j = w j) →
    |Real.log (p z) - Real.log (p w)| ≤ L * dist (z i) (w i)

def marginalMap (g : B ⊆ D) (p : C(↥D → Circle,ℝ)) : C(↥B → Circle,ℝ) :=
  ⟨marginal g p, (continuous_marginal_param g continuous_id).comp
    ((continuous_const (y := p)).prodMk continuous_id)⟩

theorem marginalMap_apply (g : B ⊆ D) (p : C(↥D → Circle,ℝ)) (z : ↥B → Circle) :
    marginalMap g p z = marginal g p z := rfl

theorem continuous_marginalMap (g : B ⊆ D) : Continuous (marginalMap g) :=
  ContinuousMap.continuous_of_continuous_uncurry (marginalMap g)
    (continuous_marginal_param g continuous_id)

theorem marginalMap_pos (g : B ⊆ D) {p : C(↥D → Circle,ℝ)} (hp : ∀ z, 0 < p z)
    (z : ↥B → Circle) : 0 < marginalMap g p z := marginal_pos g hp z

private theorem log_marginal_le (g : B ⊆ D) {p : C(↥D → Circle,ℝ)} (hp : ∀ z, 0 < p z)
    {z w : ↥B → Circle} {C : ℝ}
    (h : ∀ u, Real.log (p (put g u z)) - Real.log (p (put g u w)) ≤ C) :
    Real.log (marginalMap g p z) - Real.log (marginalMap g p w) ≤ C := by
  have hi (v : ↥B → Circle) :
      Integrable (fun u => p (put g u v)) (XY.product (↥D)) :=
    (p.continuous.comp (continuous_put_param g continuous_id continuous_const)
      ).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [sub_le_iff_le_add, ← Real.log_exp C,
    ← Real.log_mul (Real.exp_pos _).ne' (marginalMap_pos g hp w).ne']
  apply Real.log_le_log (marginalMap_pos g hp z)
  rw [marginalMap_apply, marginalMap_apply, marginal, marginal, ← integral_const_mul]
  refine integral_mono (hi z) ((hi w).const_mul _) fun u => ?_
  apply (Real.log_le_log_iff (hp _) (mul_pos (Real.exp_pos _) (hp _))).mp
  rw [Real.log_mul (Real.exp_pos _).ne' (hp _).ne', Real.log_exp]
  exact sub_le_iff_le_add.mp (h u)

theorem LogChord.marginalMap {p : C(↥D → Circle,ℝ)} (ha : LogChord L p)
    (g : B ⊆ D) (hp : ∀ z, 0 < p z) : LogChord L (Patch.marginalMap g p) := by
  intro i z w he
  have h (u : ↥D → Circle) :
      |Real.log (p (put g u z)) - Real.log (p (put g u w))| ≤ L * dist (z i) (w i) := by
    refine (ha ⟨i.val,g i.property⟩ _ _ ?_).trans_eq ?_
    · intro j hj
      by_cases hB : j.val ∈ B
      · simp only [put, dite_eq_left hB]
        exact he ⟨j.val,hB⟩ (fun hji => hj (Subtype.ext (congrArg (fun v : ↥B => v.val) hji)))
      · simp [put, hB]
    · simp only [put, dite_eq_left i.property]
  exact abs_sub_le_iff.mpr
    ⟨log_marginal_le g hp (fun u => (abs_sub_le_iff.mp (h u)).1),
      log_marginal_le g hp (fun u => (abs_sub_le_iff.mp (h u)).2)⟩

def ratioTest (β : ℝ) (p q : C(↥B → Circle,ℝ)) (hp : ∀ z, 0 < p z) (hq : ∀ z, 0 < q z) :
    C(↥B → Circle,ℝ) :=
  ⟨fun z => (Real.log (p z) - Real.log (q z)) / (12 * |β|),
    ((p.continuous.log (fun z => (hp z).ne')).sub
      (q.continuous.log (fun z => (hq z).ne'))).div_const _⟩

theorem ratioTest_apply (β : ℝ) (p q : C(↥B → Circle,ℝ))
    (hp : ∀ z, 0 < p z) (hq : ∀ z, 0 < q z) (z : ↥B → Circle) :
    ratioTest β p q hp hq z = (Real.log (p z) - Real.log (q z)) / (12 * |β|) := rfl

theorem unitTest_ratioTest {p q : C(↥B → Circle,ℝ)} (hβ : 0 < β)
    (hp : ∀ z, 0 < p z) (hq : ∀ z, 0 < q z)
    (ha : LogChord (6 * |β|) p) (hb : LogChord (6 * |β|) q) :
    UnitTest B (ratioTest β p q hp hq) := by
  intro i z w he
  have ht : 0 < 12 * |β| := by positivity
  rw [ite_eq_left i.property, ratioTest_apply, ratioTest_apply, ← sub_div, sub_sub_sub_comm,
    abs_div, abs_of_pos ht, div_le_iff₀ ht]
  exact ((abs_sub _ _).trans (add_le_add (ha i z w he) (hb i z w he))).trans_eq (by ring)

theorem continuous_ratioTest_param {X : Type*} [TopologicalSpace X] (β : ℝ)
    {p q : X → C(↥B → Circle,ℝ)} (cp : Continuous p) (cq : Continuous q)
    (hp : ∀ u z, 0 < p u z) (hq : ∀ u z, 0 < q u z) :
    Continuous (fun u => ratioTest β (p u) (q u) (hp u) (hq u)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact ((((cp.comp continuous_fst).eval continuous_snd).log (fun x => (hp x.1 x.2).ne')).sub
    (((cq.comp continuous_fst).eval continuous_snd).log (fun x => (hq x.1 x.2).ne'))).div_const _

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch
end
end
