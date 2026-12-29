module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Volume.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Stage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The averaged entropy at a fixed digit depth

Sum the branch bounds with the actual probability of the measured
digits. Branches of probability zero carry no weight on either side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Volume

open Filter MeasureTheory
open scoped Topology

open UniqueCFT.Entropy
open Plane (layer data sample block block_sdiff block_mono measurable_word)

variable {n k : ℕ} {Z A B : Finset Sweep.Site} {T : Finset Site} {V : ℝ}

theorem card_pattern (k : ℕ) (A : Finset Sweep.Site) :
    (Fintype.card (UniqueCFT.Entropy.Pattern (block k A)) : ℝ) = 2 ^ (A.card * k) := by
  have h : (block k A).card = A.card * k := by
    rw [block,Finset.card_product,Finset.card_range]
  have h' : Fintype.card (UniqueCFT.Entropy.Pattern (block k A)) = 2 ^ (block k A).card := by
    change Fintype.card (↥(block k A) → Bool) = _
    simp
  rw [h',h,Nat.cast_pow,Nat.cast_ofNat]

section Record

variable (c : Cut n Z A B T)

include c

theorem region_left : A ⊆ layer n \ Z := by
  rw [← c.cover]
  intro x hx
  exact Finset.mem_sdiff.mpr ⟨by grind,Finset.disjoint_right.mp c.left hx⟩

theorem region_rest : (layer n \ Z) \ A = B := by
  rw [← c.cover]
  ext x
  have h₁ : x ∈ B → x ∉ Z := fun h => Finset.disjoint_right.mp c.right h
  have h₂ : x ∈ B → x ∉ A := fun h => Finset.disjoint_right.mp c.apart h
  simp only [Finset.mem_sdiff,Finset.mem_union]
  tauto

theorem weight_cell (p : UniqueCFT.Entropy.Pattern (block k Z)) :
    UniqueCFT.Entropy.weight (data (sample n)) p =
      ∫ m in cell k Z ⁻¹' {p}, (cube n).dens (flat Z) m ∂haar :=
  data_real ((by grind : flat Z ⊆ flat Z ∪ flat A ∪ flat B).trans (box_layer c))
    (measurableSet_cylinder p) fun _ _ h => slot_congr (i := p) h

/-- Bound for the averaged entropy at digit depth `k`. -/
theorem stage_bound (hV : 0 ≤ V) (k : ℕ) :
    Plane.stage (data (sample n)) (layer n) k Z A ≤
      9 * V * min 1 (cmi (sample n) (flat Z) (flat A) (flat B) + 2 * defect n k) +
        17 * Real.exp (-V) + 4 * defect n k ^ 2 * Real.log (2 ^ (A.card * k)) +
          16 * (cube n).expect (above n Z A B T V) := by
  let D := (cube n).dens (flat Z)
  have cD : Continuous D := (cube n).continuous_dens _
  have pD (m : Config) : 0 < D m := (cube n).dens_pos _ _
  let e := defect n k
  have he : 0 ≤ e := sub_nonneg.mpr (Real.one_le_exp
    (mul_nonneg (by norm_num) (mul_nonneg (rate_nonneg n) (width_nonneg k))))
  let K := 17 * Real.exp (-V) + 4 * e ^ 2 * Real.log (2 ^ (A.card * k))
  let M := fun m => min 1 (price n Z A B m + 2 * e)
  let R := fun m => 9 * V * M m + K + 16 * tail n Z A B T V m
  let S := fun p : UniqueCFT.Entropy.Pattern (block k Z) =>
    UniqueCFT.Entropy.entropy (reduction (PinnedLaw (data (sample n)) p) (block k A) (block k B))
  have cM : Continuous M := continuous_const.min ((continuous_price c).add continuous_const)
  have hR : (fun m => D m * R m) = fun m =>
      9 * V * (D m * M m) + K * D m + 16 * (D m * tail n Z A B T V m) := by
    funext m
    change D m * (9 * V * M m + K + 16 * tail n Z A B T V m) = _
    ring
  have c₁ : Continuous fun m => 9 * V * (D m * M m) := continuous_const.mul (cD.mul cM)
  have c₂ : Continuous fun m => K * D m := continuous_const.mul cD
  have c₃ : Continuous fun m => 16 * (D m * tail n Z A B T V m) :=
    continuous_const.mul (continuous_tail c V)
  have cR : Continuous fun m => D m * R m := by
    rw [hR]
    exact (c₁.add c₂).add c₃
  have hb (p : UniqueCFT.Entropy.Pattern (block k Z)) :
      UniqueCFT.Entropy.weight (data (sample n)) p * S p ≤
        ∫ m in cell k Z ⁻¹' {p}, D m * R m ∂haar := by
    have hw := weight_cell c p
    by_cases hp : UniqueCFT.Entropy.weight (data (sample n)) p = 0
    · rw [hp,zero_mul]
      rw [hp] at hw
      have hz := (integral_eq_zero_iff_of_nonneg (fun m => (pD m).le)
        (integrable cD haar).integrableOn).mp hw.symm
      refine le_of_eq (Eq.symm (integral_eq_zero_of_ae ?_))
      filter_upwards [hz] with m hm
      change D m * R m = 0
      rw [show D m = 0 from hm,zero_mul]
    rw [hw,← integral_mul_const]
    refine setIntegral_mono_on ((integrable cD haar).mul_const _).integrableOn
      (integrable cR haar).integrableOn (measurable_slot k Z p) fun m hm => ?_
    obtain rfl : cell k Z m = p := hm
    refine mul_le_mul_of_nonneg_left ((branch c hp hV).trans_eq ?_) (pD m).le
    rw [card_pattern]
    change 9 * V * M m + 17 * Real.exp (-V) + 4 * e ^ 2 * Real.log (2 ^ (A.card * k)) + _ = _
    rw [add_assoc (9 * V * M m)]
  have hs : Plane.stage (data (sample n)) (layer n) k Z A =
      ∑ p, UniqueCFT.Entropy.weight (data (sample n)) p * S p := by
    have ha := block_mono (le_refl k) (region_left c)
    rw [block_sdiff] at ha
    rw [Plane.stage,Pinned.profile_of_subset _ ha]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [finiteEntropy,← block_sdiff,← block_sdiff,region_rest c]
  have h₁ : (∫ m, D m ∂haar) = 1 := (integral_mean _ (cube n).continuous).trans (cube n).one
  rw [hs]
  refine (Finset.sum_le_sum fun p _ => hb p).trans ?_
  have i₁ : Integrable (fun m => 9 * V * (D m * M m) + K * D m) haar :=
    integrable (c₁.add c₂) haar
  rw [Amplitude.Schmidt.sum_cells (measurable_cell k Z) (integrable cR haar),hR,
    integral_add i₁ (integrable c₃ haar),
    integral_add (integrable c₁ haar) (integrable c₂ haar),
    integral_const_mul,integral_const_mul,integral_const_mul,h₁,mul_one]
  have h₂ := mul_le_mul_of_nonneg_left (average_min c (2 * e))
    (show 0 ≤ 9 * V by positivity)
  have h₃ := average_tail c V
  change (∫ m, D m * tail n Z A B T V m ∂haar) = _ at h₃
  rw [h₃]
  refine (add_le_add (add_le_add h₂ le_rfl) le_rfl).trans_eq ?_
  unfold K
  rw [← add_assoc]

end Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Volume
end
