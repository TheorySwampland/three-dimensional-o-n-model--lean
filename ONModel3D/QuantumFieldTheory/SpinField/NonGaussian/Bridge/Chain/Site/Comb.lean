module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site.Limit

/-! Finite nonnegative combinations of leg windows and mark windows. Every mass is the corresponding combination of the masses of the single windows, on each graph and in the limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site

open MeasureTheory Filter Signed
open scoped ENNReal Topology
variable {P ι : Type} {U : Ultrafilter ι} {A : ι → Place P} {C : P → ℝ} {D : ℝ}
  {x : ∀ i, (A i).I}

/-- A finite combination of windows. -/
def comb {I K : Type} (T : Finset K) (t : K → ℝ) (a : K → I → ℝ) : I → ℝ := ∑ p ∈ T, t p • a p

theorem comb_nonneg {I K : Type} {T : Finset K} {t : K → ℝ} {a : K → I → ℝ} (ht : 0 ≤ t)
    (ha : ∀ p, 0 ≤ a p) : 0 ≤ comb T t a :=
  Finset.sum_nonneg fun p _ => smul_nonneg (ht p) (ha p)

theorem comb_le {I K : Type} {T : Finset K} {t c : K → ℝ} {a : K → I → ℝ} {w : I → ℝ} {d : ℝ}
    (ht : 0 ≤ t) (hw : 0 ≤ w) (ha : ∀ p ∈ T, a p ≤ c p • w) (hd : ∑ p ∈ T, t p * c p ≤ d) :
    comb T t a ≤ d • w := fun i => by
  rw [comb,Finset.sum_apply]
  refine (Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (ha p hp i) (ht p)).trans ?_
  simp only [Pi.smul_apply,smul_eq_mul,← mul_assoc,← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right hd (hw i)

section
variable {K₁ K₂ K₃ K₄ : Type} (T₁ : Finset K₁) (T₂ : Finset K₂) (T₃ : Finset K₃) (T₄ : Finset K₄)

private theorem turn₂ (f : K₁ → K₂ → ℝ) :
    ∑ q ∈ T₂, ∑ p ∈ T₁, f p q = ∑ p ∈ T₁, ∑ q ∈ T₂, f p q := Finset.sum_comm

private theorem turn₃ (f : K₁ → K₂ → K₃ → ℝ) :
    ∑ r ∈ T₃, ∑ q ∈ T₂, ∑ p ∈ T₁, f p q r = ∑ p ∈ T₁, ∑ q ∈ T₂, ∑ r ∈ T₃, f p q r := by
  simp only [turn₂ T₁ T₂]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_comm

private theorem turn₄ (f : K₁ → K₂ → K₃ → K₄ → ℝ) :
    ∑ s ∈ T₄, ∑ r ∈ T₃, ∑ q ∈ T₂, ∑ p ∈ T₁, f p q r s =
      ∑ p ∈ T₁, ∑ q ∈ T₂, ∑ r ∈ T₃, ∑ s ∈ T₄, f p q r s := by
  simp only [turn₃ T₁ T₂ T₃]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ => Finset.sum_comm
end

namespace Place
variable (B : Place P) (y : B.I) (T T' : Finset P) (K : Finset ℕ) (t t' : P → ℝ) (s : ℕ → ℝ)

theorem legMass_comb : B.legMass y (comb T t B.leg) = ∑ p ∈ T, t p * B.legMass y (B.leg p) := by
  simp only [legMass,comb,weigh_comb]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by ring

theorem armMass_comb : B.armMass y (comb K s B.mark) (comb T' t' B.leg) =
    ∑ k ∈ K, ∑ p ∈ T', s k * t' p * B.armMass y (B.mark k) (B.leg p) := by
  simp only [armMass,comb,weigh_comb,weigh_out]
  simp only [Finset.mul_sum]
  refine Eq.trans ?_ (turn₂ ..)
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun k _ => by ring

theorem legLeg_comb : B.legLeg y (comb T t B.leg) (comb T t B.leg) =
    ∑ p ∈ T, ∑ q ∈ T, t p * t q * B.legLeg y (B.leg p) (B.leg q) := by
  simp only [legLeg,comb,weigh_comb,weigh_out]
  simp only [Finset.mul_sum]
  refine Eq.trans ?_ (turn₂ ..)
  exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by ring

theorem legArm_comb : B.legArm y (comb T t B.leg) (comb K s B.mark) (comb T' t' B.leg) =
    ∑ p ∈ T, ∑ k ∈ K, ∑ q ∈ T', t p * s k * t' q * B.legArm y (B.leg p) (B.mark k) (B.leg q) := by
  simp only [legArm,comb,weigh_comb,weigh_out]
  simp only [Finset.mul_sum]
  refine Eq.trans ?_ (turn₃ ..)
  exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun p _ => by ring

theorem armArm_comb : B.armArm y (comb K s B.mark) (comb T' t' B.leg) (comb K s B.mark)
      (comb T' t' B.leg) = ∑ k ∈ K, ∑ p ∈ T', ∑ l ∈ K, ∑ q ∈ T', s k * t' p * (s l * t' q) *
        B.armArm y (B.mark k) (B.leg p) (B.mark l) (B.leg q) := by
  simp only [armArm,comb,weigh_comb,weigh_out]
  simp only [Finset.mul_sum]
  refine Eq.trans ?_ (turn₄ ..)
  exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun k _ => by ring

theorem legArm_marks (a b : B.I → ℝ) : B.legArm y a (comb K s B.mark) b =
    ∑ k ∈ K, s k * B.legArm y a (B.mark k) b := by
  simp only [legArm,comb,weigh_comb,weigh_out]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem armArm_marks (a b : B.I → ℝ) : B.armArm y (comb K s B.mark) a (comb K s B.mark) b =
    ∑ k ∈ K, ∑ l ∈ K, s k * s l * B.armArm y (B.mark k) a (B.mark l) b := by
  simp only [armArm,comb,weigh_comb,weigh_out]
  simp only [Finset.mul_sum]
  refine Eq.trans ?_ (turn₂ ..)
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring

theorem legTail_marks (a b : B.I → ℝ) : B.legTail y a (comb K s B.mark) (comb K s B.mark) b =
    ∑ k ∈ K, ∑ l ∈ K, s k * s l * B.legTail y a (B.mark k) (B.mark l) b := by
  simp only [legTail,comb,weigh_comb,weigh_out]
  simp only [Finset.mul_sum]
  refine Eq.trans ?_ (turn₂ ..)
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
end Place

/-- Finite combinations stay below fixed multiples of the base windows. -/
theorem Regular.within (h : Regular A C D U) (T T' : Finset P) (K : Finset ℕ) {t t' : P → ℝ}
    {s : ℕ → ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t') (hs : 0 ≤ s) : ∃ n c, Within A n c
      (fun i => comb T t (A i).leg) (fun i => comb K s (A i).mark) fun i => comb T' t' (A i).leg := by
  obtain ⟨n,hn⟩ := K.exists_nat_subset_range
  let u (T : Finset P) (t : P → ℝ) := ∑ p ∈ T, t p * |C p|
  have hu (T : Finset P) {t : P → ℝ} (ht : 0 ≤ t) : 0 ≤ u T t :=
    Finset.sum_nonneg fun p _ => mul_nonneg (ht p) (abs_nonneg _)
  have hv : 0 ≤ ∑ k ∈ K, s k := Finset.sum_nonneg fun k _ => hs k
  have ha (i : ι) (p : P) : (A i).leg p ≤ |C p| • (A i).w := (h.leg_le i p).trans fun j =>
    mul_le_mul_of_nonneg_right (le_abs_self _) ((A i).ordinary j)
  have h₁ := hu T ht
  have h₂ := hu T' ht'
  refine ⟨n,1+u T t+u T' t'+∑ k ∈ K, s k,by linarith,fun i => comb_nonneg ht (A i).leg_nonneg,
    fun i => comb_nonneg hs (A i).mark_nonneg,fun i => comb_nonneg ht' (A i).leg_nonneg,
    fun i => comb_le ht (A i).ordinary (fun p _ => ha i p) ?_,
    fun i => comb_le (c := fun _ => 1) hs ((A i).marks_nonneg n) (fun k hk => ?_) ?_,
    fun i => comb_le ht' (A i).ordinary (fun p _ => ha i p) ?_⟩
  · change u T t ≤ _; linarith
  · rw [one_smul]
    exact Finset.single_le_sum (fun j _ => (A i).mark_nonneg j) (hn hk)
  · simp only [mul_one]; linarith
  · change u T' t' ≤ _; linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site
end
