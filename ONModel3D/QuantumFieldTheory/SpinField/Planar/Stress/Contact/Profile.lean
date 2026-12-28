module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Comparison

/-! Window costs for one or two distinguished legs. Inactive legs are assigned
unit physical scale, since the tests live in a fixed compact region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology InnerProductSpace ContDiff

namespace ContactGrid

variable {n : ℕ} {b : Spacing} {x : Site} {Y : Fin n → Finset Site}
    {g : Fin n → Site → ℝ} {u R d M : ℝ}

/-- A single leg assigned a variable scale. -/
def legScale (i : Fin n) (u : ℝ) (k : Fin n) : ℝ := if k = i then u else 1

theorem legScale_prod (i : Fin n) (u : ℝ) : ∏ k, legScale i u k = u := by
  simp [legScale]

theorem legScale_power (i : Fin n) (u p : ℝ) : ∏ k, legScale i u k ^ p = u ^ p := by
  simp [legScale, apply_ite (fun z : ℝ => z ^ p)]

theorem windowCost_leg (i : Fin n) (d u M : ℝ) :
    windowCost d (legScale i u) (fun _ => M) = M ^ n * u ^ (3 - d) := by
  rw [windowCost, Finset.prod_mul_distrib, Fin.prod_const, legScale_power]

theorem windowCost_freeze (i : Fin n) (d u M : ℝ) :
    windowCost d (legScale i u) (fun k => M * legScale i u k) =
      M ^ n * u * u ^ (3 - d) := by
  rw [windowCost, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Fin.prod_const, legScale_prod, legScale_power]

theorem windowCost_pair (i k : Fin n) (d M : ℝ) (hu : 0 ≤ u) :
    windowCost d (fun t => legScale i u t * legScale k u t) (fun _ => M) =
      M ^ n * (u ^ (3 - d) * u ^ (3 - d)) := by
  have hp (j t : Fin n) : 0 ≤ legScale j u t := by
    unfold legScale
    split <;> positivity
  simp only [windowCost, Real.mul_rpow (hp _ _) (hp _ _), Finset.prod_mul_distrib,
    Fin.prod_const, legScale_power]

def Region (b : Spacing) (R : ℝ) (x : Site) (Y : Fin n → Finset Site) : Prop :=
  ∀ i y, y ∈ Y i → b.val * ‖y - x‖ ≤ R

def Localizes (b : Spacing) (r : ℝ) (x : Site) (Y : Finset Site) (g : Site → ℝ) : Prop :=
  ∀ y, y ∈ Y → g y ≠ 0 → b.val * ‖y - x‖ ≤ r

theorem Region.leg (hy : Region b R x Y) (i : Fin n) (hb : b.val ≤ u) (hu : u ≤ 1)
    (hM : 0 ≤ M) (hg : ∀ k y, y ∈ Y k → |g k y| ≤ M)
    (hi : Localizes b (R * u) x (Y i) (g i)) :
    Envelope b R x Y g (legScale i u) (fun _ => M) := by
  refine ⟨fun k => ?_, fun k => ?_, fun _ => hM, hg, fun k y hm hn => ?_⟩
  · unfold legScale
    split
    · exact hb
    · exact hb.trans hu
  · unfold legScale
    split
    · exact hu
    · exact le_rfl
  · by_cases hk : k = i
    · subst k
      simpa only [legScale, ite_true] using hi y hm hn
    · simpa only [legScale, ite_eq_right hk, mul_one] using hy k y hm

theorem Region.full (hy : Region b R x Y) (hb : b.val ≤ 1)
    (hM : 0 ≤ M) (hg : ∀ k y, y ∈ Y k → |g k y| ≤ M) :
    Envelope b R x Y g (fun _ => 1) (fun _ => M) :=
  ⟨fun _ => hb, fun _ => le_rfl, fun _ => hM, hg,
    fun k y hm _ => (hy k y hm).trans_eq (mul_one _).symm⟩

theorem legScale_mem (i k : Fin n) (hu : u ≤ 1) :
    legScale i u k ∈ Set.Icc u 1 := by
  unfold legScale
  split
  · exact ⟨le_rfl, hu⟩
  · exact ⟨hu, le_rfl⟩

theorem legScale_pair_mem {i k : Fin n} (hk : k ≠ i) (hu : u ≤ 1) (t : Fin n) :
    legScale i u t * legScale k u t ∈ Set.Icc u 1 := by
  by_cases hi : t = i
  · subst t
    simp [legScale, hk.symm, hu]
  · rw [show legScale i u t = 1 from ite_eq_right hi, one_mul]
    exact legScale_mem _ _ hu

theorem Region.pair (hy : Region b R x Y) {i k : Fin n} (hk : k ≠ i)
    (hb : b.val ≤ u) (hu : u ≤ 1) (hM : 0 ≤ M)
    (hg : ∀ t y, y ∈ Y t → |g t y| ≤ M)
    (hi : Localizes b (R * u) x (Y i) (g i))
    (hk' : Localizes b (R * u) x (Y k) (g k)) :
    Envelope b R x Y g (fun t => legScale i u t * legScale k u t) (fun _ => M) := by
  refine ⟨fun t => hb.trans (legScale_pair_mem hk hu t).1,
    fun t => (legScale_pair_mem hk hu t).2, fun _ => hM, hg, fun t y hm hn => ?_⟩
  by_cases ht : t = i
  · subst t
    simpa [legScale, hk.symm] using hi y hm hn
  by_cases ht' : t = k
  · subst t
    simpa [legScale, hk] using hk' y hm hn
  simpa [legScale, ht, ht'] using hy t y hm

end ContactGrid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
