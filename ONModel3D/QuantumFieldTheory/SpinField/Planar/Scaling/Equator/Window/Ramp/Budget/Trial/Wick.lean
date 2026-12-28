module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wick.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Polynomial.Word
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Boundary

/-!
# Matchings of magnetic legs at any true wall

The moment of any list of window coordinates in a finite region, given any true
spins outside, is at most the matching polynomial of the list. A single leg
costs the averaged magnetization at the aligned wall. A pair costs the averaged
two-point function of the free state on the whole lattice. A window may occur
several times, and only pairs of positions in the list are matched.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wick
open MeasureTheory Finset StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open Magnetic (Tag)
open Stress.Fixed.Construction.WallGate (first last)
open Stiffness.Slab (kernel)
open FixedCenter.Large.Wick (matching matching_empty matching_eq matching_insert)
open scoped InnerProductSpace

theorem matching_nonneg {ι : Type} [DecidableEq ι] {b : ι → ℝ} {Q : ι → ι → ℝ}
    (hQ : ∀ i j, Q i j = Q j i) (S : Finset ι) (hb : ∀ i ∈ S, 0 ≤ b i)
    (hn : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ Q i j) : 0 ≤ matching b Q S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · rw [matching_empty]
      exact zero_le_one
    · have h (R : Finset ι) (hR : R ⊂ S) : 0 ≤ matching b Q R :=
        ih R hR (fun i hi => hb i (hR.1 hi)) fun i hi j hj => hn i (hR.1 hi) j (hR.1 hj)
      have he := erase_ssubset hi
      rw [matching_eq hQ hi]
      exact add_nonneg (mul_nonneg (hb i hi) (h _ he)) (sum_nonneg fun j hj =>
        mul_nonneg (hn i hi j (mem_of_mem_erase hj))
          (h _ (Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) he)))

/-- The matching bound with conditions on the legs of the list only. -/
theorem crest_matching {T : Finset Site} {β : ℝ} (hβ : 0 ≤ β) (o : ↥T) {ι : Type} [DecidableEq ι]
    (t : ι → Tag) {b : ι → ℝ} {Q : ι → ι → ℝ} (S : Finset ι)
    (hb : ∀ i ∈ S, crest β o t {i} ≤ b i)
    (hQ : ∀ i ∈ S, ∀ j ∈ S, (∑ x : ↥T, |coeff (t i) x| * ∑ y : ↥T, |coeff (t j) y| *
      kernel (N := 2) 0 1 (first o) (last o) (XY.freeCoupling β T T)
        (fun k : ↥T => push β T k.val) x y) ≤ Q i j)
    (hQ' : ∀ i j, Q i j = Q j i) : crest β o t S ≤ matching b Q S := by
  have hL := XY.freeCoupling_nonneg hβ T T
  have ha : (0 : ↥T → ℝ) ≤ fun k => push β T k.val := fun k => push_nonneg hβ T k.val
  have hp (i : ι) : (0 : ↥T → ℝ) ≤ fun y => |coeff (t i) y| := fun y => abs_nonneg _
  have hn (R : Finset ι) : 0 ≤ crest β o t R := cosine_nonneg (first o) (last o) hL ha hp R
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
    · rw [matching_empty, crest, state, LeeYang.mean, div_le_one (LeeYang.partition_pos
        (Stiffness.Slab.continuous_act _ _ _ _ _))]
      simp only [cosine, prod_empty, one_mul, LeeYang.partition, le_refl]
    · have h (R : Finset ι) (hR : R ⊂ S) : crest β o t R ≤ matching b Q R :=
        ih R hR (fun i hi => hb i (hR.1 hi)) fun i hi j hj => hQ i (hR.1 hi) j (hR.1 hj)
      have hc := erase_ssubset hj
      rw [← insert_erase hj, matching_insert hQ' (notMem_erase j S)]
      refine (state_insert (first o) (last o) hL ha hp (notMem_erase j S)).trans
        (add_le_add ?_ (sum_le_sum fun i hi => ?_))
      · exact mul_le_mul (hb j hj) (h _ hc) (hn _) ((hn _).trans (hb j hj))
      · have hi' := mem_of_mem_erase hi
        exact mul_le_mul (hQ j hj i hi')
          (h _ (Finset.ssubset_of_subset_of_ssubset (erase_subset i _) hc)) (hn _)
          ((kernel_sum_nonneg (first o) (last o) hL (hp j) (hp i)).trans (hQ j hj i hi'))

theorem wall {ν : Channel.State} (hν : IsFreeBoundaryState betaChi ν)
    {T : Finset Site} {A : Finset Tag} (ha : ∀ j ∈ A, j.2.1 ⊆ T)
    {m : Tag → ℝ} {B : Tag → Tag → ℝ}
    (hm : ∀ j ∈ A, |j.2.2| / j.2.1.card *
      (∑ x ∈ j.2.1, ∫ σ, (σ x).val 0 ∂(updateLaw betaChi T XY.aligned).toMeasure) ≤ m j)
    (hB : ∀ j ∈ A, ∀ k ∈ A, |j.2.2| / j.2.1.card * (|k.2.2| / k.2.1.card) *
      (∑ x ∈ j.2.1, ∑ y ∈ k.2.1, ∫ σ, ⟪(σ x).val, (σ y).val⟫_ℝ ∂ν.toMeasure) ≤ B j k)
    (hB' : ∀ j k, B j k = B k j)
    (τ : Channel.Field) :
    Magnetic.Signs.WordBound (updateLaw betaChi T τ) A m B := by
  intro ι _ S t k ht
  rcases T.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · have he (i : ι) (hi : i ∈ S) : (t i).2.1 = ∅ := subset_empty.mp (ha _ (ht i hi))
    rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp [matching_empty]
    · have h₀ (σ : Channel.Field) : ∏ x ∈ S, Magnetic.Signs.leg (t x) (k x) σ = 0 := by
        refine prod_eq_zero hi ?_
        rw [Magnetic.Signs.leg, Relay.reading_apply, he i hi, sum_empty, mul_zero]
      simp only [h₀, integral_zero, abs_zero]
      refine matching_nonneg (fun i j => hB' _ _) S (fun i hi => ?_) fun i hi j hj => ?_
      · have h := hm _ (ht i hi)
        rwa [he i hi, sum_empty, mul_zero] at h
      · have h := hB _ (ht i hi) _ (ht j hj)
        rwa [he i hi, sum_empty, mul_zero] at h
  · let o : ↥T := ⟨x, hx⟩
    refine (wall_le betaChi_pos.le o τ S t k fun i hi => ha _ (ht i hi)).trans
      (crest_matching betaChi_pos.le o t S (fun i hi => ?_) (fun i hi j hj => ?_)
        fun i j => hB' _ _)
    · rw [crest_single o t (ha _ (ht i hi))]
      exact hm _ (ht i hi)
    · exact (crest_pair hν o (ha _ (ht i hi)) (ha _ (ht j hj))).trans
        (hB _ (ht i hi) _ (ht j hj))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wick
end
