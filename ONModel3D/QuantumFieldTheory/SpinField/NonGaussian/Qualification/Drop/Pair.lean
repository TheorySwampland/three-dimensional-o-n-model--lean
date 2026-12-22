module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification.Drop.Curvature
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The slab difference is a positive definite kernel on the
transverse plane. Its total over a translated family decreases in the
separation. Its variation between two sites gains an extra inverse
power of the separation by taking a transfer difference of the
reflected norm of their spin difference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification

open MeasureTheory ProbabilityTheory Threshold
open Critical (spinSignal spinSignal_local)
open QFTInfra.LatticeMaximalCorrelation (Normal IsLocalL2)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {x y : Site} {t s : ℕ}

def planeValue (ν : ProbabilityMeasure (SpinConfiguration 2)) (t : ℕ) (x : Site) : ℝ :=
  twoPoint ν (x + Pi.single 0 (t : ℤ))

def planeDiff (ν : ProbabilityMeasure (SpinConfiguration 2)) (t r : ℕ) (x : Site) : ℝ :=
  planeValue ν t x - planeValue ν (t+r) x

@[simp] theorem planeValue_zero (ν : ProbabilityMeasure (SpinConfiguration 2)) (t : ℕ) :
    planeValue ν t 0 = axial ν t := by rw [planeValue, zero_add, axial]

theorem pair_plane (hν : IsFreeBoundaryState betaChi ν) (hy : y 0 = 0)
    (x : Site) (d j : ℕ) :
    (Normal.axis 0).pair ν.toMeasure (-(d : ℤ)) (spinSignal 0 x) (spinSignal 0 y) j =
      planeValue ν (d+j) (x-y) := by
  obtain ⟨hr, hs, _⟩ := reflected hν
  rw [hs.pair_signal hr.stationary, planeValue, twoPoint_eq, Normal.mirror, Normal.axis_ht,
    hy, mul_zero, sub_zero, Normal.axis_v, ← Pi.single_smul, smul_eq_mul, mul_one,
    show -(d : ℤ) - j = -↑(d+j : ℕ) by omega, Pi.single_neg]
  congr 1
  abel

theorem plane_variation (hν : IsFreeBoundaryState betaChi ν)
    (hx : x 0 = 0) (d t r : ℕ) :
    axial ν (d+t) - axial ν (d+t+r) - planeDiff ν (d+t) r x ≤
      (r : ℝ) / (2 * t + 1) * (axial ν d - planeValue ν d x) := by
  let n := Normal.axis 0
  let k := -(d : ℤ)
  let F := spinSignal (N := 2) 0 x - spinSignal 0 0
  have hr := (reflected hν).1
  have h₁ := spinSignal_local ν 0 x
  have h₂ := spinSignal_local ν 0 0
  have hF : IsLocalL2 ν.toMeasure ({x} ∪ {0} : Set Site) F :=
    (h₁.mono Set.subset_union_left).sub (h₂.mono Set.subset_union_right)
  have hf := (Set.finite_singleton x).union (Set.finite_singleton (0 : Site))
  have hs : ({x} ∪ {0} : Set Site) ⊆ {z | k ≤ n.ht z} := by
    simp only [Set.union_subset_iff, Set.singleton_subset_iff, Set.mem_ofPred_eq, n, k,
      Normal.axis_ht, hx, Pi.zero_apply]
    omega
  have h := n.pair_diff_span_le hr hf hs hf hs hF hF t r
  rw [Real.sqrt_mul_self (n.pair_nonneg hr hf hs hF 0)] at h
  have he (j : ℕ) : n.pair ν.toMeasure k F F j =
      2 * (axial ν (d+j) - planeValue ν (d+j) x) := by
    rw [n.pair_sub_self hr k h₁.memLp h₂.memLp, n.pair_comm hr k h₂.memLp h₁.memLp]
    simp only [n, k, pair_plane hν hx, pair_plane hν (Pi.zero_apply 0), sub_self,
      sub_zero, planeValue_zero]
    ring
  rw [he, he, he, Nat.add_zero, ← Nat.add_assoc] at h
  unfold planeDiff
  linarith only [(le_abs_self _).trans h]

private theorem pair_drop_mono (hν : IsFreeBoundaryState betaChi ν)
    {S : Set Site} {F : SpinConfiguration 2 → ℝ}
    (hf : S.Finite) (hs : S ⊆ {x | 0 ≤ (Normal.axis 0).ht x})
    (hF : IsLocalL2 ν.toMeasure S F) (hst : s ≤ t) (r : ℕ) :
    let f := (Normal.axis 0).pair ν.toMeasure 0 F F
    f t - f (t+r) ≤ f s - f (s+r) := by
  intro f
  have ha : Antitone (Normal.dropSeq f) :=
    antitone_nat_of_succ_le ((Normal.axis 0).pair_convex (reflected hν).1 hf hs hF)
  induction r with
  | zero => simp
  | succ r ih =>
    have hh := ha (Nat.add_le_add_right hst r)
    unfold Normal.dropSeq at hh
    rw [← Nat.add_assoc, ← Nat.add_assoc]
    linarith only [ih, hh]

/-- No monotonicity of an individual off-axis difference is needed.
Apply convexity to the entire window before expanding its pairing. -/
theorem plane_sum_drop (hν : IsFreeBoundaryState betaChi ν) {ι : Type} [Fintype ι]
    (z : ι → Site) (hz : ∀ i, z i 0 = 0) (hst : s ≤ t) (r : ℕ) :
    (∑ i, ∑ j, planeDiff ν t r (z i - z j)) ≤
      ∑ i, ∑ j, planeDiff ν s r (z i - z j) := by
  let F := fun i => spinSignal (N := 2) 0 (z i)
  have hf (i) := spinSignal_local ν 0 (z i)
  have hF : IsLocalL2 ν.toMeasure (Set.range z) (∑ i, F i) :=
    IsLocalL2.sum (fun i _ => (hf i).mono (Set.singleton_subset_iff.mpr (Set.mem_range_self i)))
  have hs : Set.range z ⊆ {x | 0 ≤ (Normal.axis 0).ht x} := by
    rintro _ ⟨i, rfl⟩
    simp [hz]
  have h := pair_drop_mono hν (Set.finite_range z) hs hF hst r
  have he (j : ℕ) : (Normal.axis 0).pair ν.toMeasure 0 (∑ i, F i) (∑ i, F i) j =
      ∑ i, ∑ l, planeValue ν j (z i - z l) := by
    let θ := (Normal.axis 0).mirror (0 - j)
    let G := fun i (ω : SpinConfiguration 2) => F i (ω ∘ θ)
    have hg (i) : MemLp (G i) 2 ν.toMeasure :=
      (hf i).memLp.comp_measurePreserving ((Normal.axis 0).mirror_preserving (reflected hν).1 _)
    have hu : MemLp (∑ i, G i) 2 ν.toMeasure :=
      by
        have hmem := memLp_finsetSum (Finset.univ : Finset ι) (fun i _ => hg i)
        rwa [show (∑ i, G i) = fun a => ∑ i, G i a by ext; exact Finset.sum_apply _ _ _]
    have heq : (fun ω : SpinConfiguration 2 => (∑ i, F i) (ω ∘ θ)) = ∑ i, G i := by
      ext ω
      simp only [Finset.sum_apply, G]
    rw [Normal.pair, heq, covariance_sum_left (fun i => (hf i).memLp) hu]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [covariance_sum_right hg (hf i).memLp]
    refine Finset.sum_congr rfl fun l _ => ?_
    change (Normal.axis 0).pair ν.toMeasure 0 (spinSignal 0 (z i)) (spinSignal 0 (z l)) j = _
    simpa only [Nat.cast_zero, neg_zero, zero_add] using pair_plane hν (hz l) (z i) 0 j
  simpa only [planeDiff, Finset.sum_sub_distrib, he] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification
end
