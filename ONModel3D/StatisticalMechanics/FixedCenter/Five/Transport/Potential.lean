module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Plan
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Linarith

/-! A potential on a cyclically monotone set, obtained by taking the infimum of
the cost increments along all finite chains starting at one fixed contact point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport

open MeasureTheory Set
open scoped NNReal

variable {E : Type*} {S : Set (E × E)} {a : E × E}

private structure Chain (S : Set (E × E)) (a : E × E) where
  n : ℕ
  z : Fin (n + 1) → E × E
  start : z 0 = a
  mem : ∀ i, z i ∈ S

namespace Chain

private def value (r : Chain S a) (C : E × E → ℝ) (x : E) : ℝ :=
  (∑ i : Fin r.n, (C ((r.z i.succ).1, (r.z i.castSucc).2) - C (r.z i.castSucc))) +
    (C (x, (r.z (Fin.last r.n)).2) - C (r.z (Fin.last r.n)))

private abbrev snoc (r : Chain S a) (b : E × E) (hb : b ∈ S) : Chain S a where
  n := r.n + 1
  z := Fin.snoc (α := fun _ => E × E) r.z b
  start := by
    rw [← Fin.castSucc_zero (n := r.n + 1), Fin.snoc_castSucc, r.start]
  mem := by
    intro i
    induction i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using hb
    | cast i => simpa only [Fin.snoc_castSucc] using r.mem i

private theorem value_snoc (r : Chain S a) (b : E × E) (hb : b ∈ S) (C : E × E → ℝ)
    (x : E) : (r.snoc b hb).value C x = r.value C b.1 + (C (x, b.2) - C b) := by
  unfold value snoc
  dsimp only
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.succ_castSucc, Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last]

private theorem value_nonneg (r : Chain S a) {C : E × E → ℝ} (h : Cyclic C S) :
    0 ≤ r.value C a.1 := by
  have hr := sub_nonneg.mpr (h _ _ r.mem (finRotate (r.n + 1)))
  rw [← Finset.sum_sub_distrib, Fin.sum_univ_castSucc] at hr
  have step (i : Fin r.n) : finRotate (r.n + 1) i.castSucc = i.succ :=
    finRotate_of_lt i.isLt
  simpa only [step, finRotate_last, r.start, value] using hr

end Chain

variable [MetricSpace E] {L : ℝ≥0} {C : E × E → ℝ}

private theorem lipschitz_inf {A : Type*} [Nonempty A] {F : A → E → ℝ}
    (hl : ∀ a x y, F a x - F a y ≤ L * dist x y)
    (hb : ∀ x, BddBelow (range fun a => F a x)) :
    LipschitzWith L (fun x => ⨅ a, F a x) := by
  have aux (x y : E) : (⨅ a, F a x) - (⨅ a, F a y) ≤ L * dist x y := by
    rw [sub_le_comm]
    refine le_ciInf fun a => ?_
    exact sub_le_iff_le_add'.mpr ((ciInf_le (hb x) a).trans (sub_le_iff_le_add.mp (hl a x y)))
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨aux x y, by rw [dist_comm]; exact aux y x⟩

private theorem increment_left (hC : LipschitzWith L C) (x y z : E) :
    C (x, z) - C (y, z) ≤ L * dist x y := by
  have h := hC.dist_le_mul (x, z) (y, z)
  rw [dist_prod_same_right, Real.dist_eq] at h
  exact (le_abs_self _).trans h

private theorem increment_right (hC : LipschitzWith L C) (x y z : E) :
    C (z, x) - C (z, y) ≤ L * dist x y := by
  have h := hC.dist_le_mul (z, x) (z, y)
  rw [dist_prod_same_left, Real.dist_eq] at h
  exact (le_abs_self _).trans h

private theorem exists_upper_potential (hC : LipschitzWith L C)
    (hs : S.Nonempty) (h : Cyclic C S) :
    ∃ φ : E → ℝ, LipschitzWith L φ ∧
      ∀ b ∈ S, ∀ x, φ x ≤ φ b.1 + (C (x, b.2) - C b) := by
  obtain ⟨a, ha⟩ := hs
  have : Nonempty (Chain S a) := ⟨⟨0, fun _ => a, rfl, fun _ => ha⟩⟩
  have hl (r : Chain S a) (x y : E) : r.value C x - r.value C y ≤ L * dist x y := by
    unfold Chain.value
    rw [add_sub_add_left_eq_sub, sub_sub_sub_cancel_right]
    exact increment_left hC _ _ _
  have hb (x : E) : BddBelow (range fun r : Chain S a => r.value C x) := by
    refine ⟨-(L * dist a.1 x), ?_⟩
    rintro _ ⟨r, rfl⟩
    change -(L * dist a.1 x) ≤ r.value C x
    linarith only [r.value_nonneg h, hl r a.1 x]
  refine ⟨fun x => ⨅ r : Chain S a, r.value C x, lipschitz_inf hl hb, ?_⟩
  intro b hb' x
  rw [← sub_le_iff_le_add]
  refine le_ciInf fun r => ?_
  have v := ciInf_le (hb x) (r.snoc b hb')
  rw [Chain.value_snoc] at v
  exact sub_le_iff_le_add.mpr v

/-- The supporting potentials can be chosen with the Lipschitz constant of the cost. -/
theorem Cyclic.exists_potential (h : Cyclic C S) (hs : S.Nonempty) (hC : LipschitzWith L C) :
    ∃ φ ψ : E → ℝ, LipschitzWith L φ ∧ LipschitzWith L ψ ∧
      (∀ x y, φ x + ψ y ≤ C (x, y)) ∧ ∀ z ∈ S, φ z.1 + ψ z.2 = C z := by
  obtain ⟨φ, hφ, hu⟩ := exists_upper_potential hC hs h
  obtain ⟨a, ha⟩ := hs
  have : Nonempty E := ⟨a.1⟩
  have hl (z x y : E) : C (z, x) - φ z - (C (z, y) - φ z) ≤ L * dist x y := by
    rw [sub_sub_sub_cancel_right]
    exact increment_right hC _ _ _
  have hb (y : E) : BddBelow (range fun x => C (x, y) - φ x) := by
    refine ⟨C a - φ a.1 - L * dist a.2 y, ?_⟩
    rintro _ ⟨x, rfl⟩
    change C a - φ a.1 - L * dist a.2 y ≤ C (x, y) - φ x
    linarith only [hu a ha x, increment_right hC a.2 y x]
  let ψ := fun y => ⨅ x, C (x, y) - φ x
  have le (x y : E) : φ x + ψ y ≤ C (x, y) := by
    exact (le_sub_iff_add_le'.mp (ciInf_le (hb y) x))
  refine ⟨φ, ψ, hφ, lipschitz_inf hl hb, le, ?_⟩
  intro b hb'
  refine le_antisymm (le _ _) ?_
  rw [← sub_le_iff_le_add']
  exact le_ciInf fun x => by linarith only [hu b hb' x]

/-- Dual attainment from cyclic monotonicity alone, even for unbounded support. -/
theorem exists_dual_of_cyclic [SecondCountableTopology E] [MeasurableSpace E]
    {π : Measure (E × E)} [IsProbabilityMeasure π] (hC : ∃ L, LipschitzWith L C)
    (hπ : Cyclic C π.support) : ∃ φ ψ, Dual univ C π φ ψ := by
  obtain ⟨L, hL⟩ := hC
  have hs : ∀ᵐ z ∂π, z ∈ π.support := Measure.support_mem_ae
  obtain ⟨φ, ψ, hφ, hψ, hle, heq⟩ := hπ.exists_potential hs.exists hL
  exact ⟨φ, ψ, ⟨L, hφ⟩, ⟨L, hψ⟩, fun x _ y _ => hle x y, hs.mono heq⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport
