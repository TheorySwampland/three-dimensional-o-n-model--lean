module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row.Peel
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row.Factor
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row.Log

/-! Removal of the rows with a large pointwise bound, slow/far.md, the successive
removal of the high rows and (9). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row

open Matrix Finset
open Schatten (Bessel bessel_of_orthogonal sum_abs_rpow_le)

variable {R C J T : Type} [Fintype R] [Fintype C] [Fintype J] [Fintype T] [DecidableEq R]


/-- The rows still kept at the time `j`. -/
def gate (A : ℕ → Matrix R R ℝ) (β : ℝ) (j : ℕ) : Matrix R R ℝ := 1 - peel A β (j+1)

/-- All removed directions up to the time `K`. -/
def lost (A : ℕ → Matrix R R ℝ) (β : ℝ) (K : ℕ) (γ : Fin (K+1) × R) : R → ℝ :=
  pick A β γ.1 γ.2

open scoped Classical in
/-- The number of the removed directions. -/
def losses (A : ℕ → Matrix R R ℝ) (β : ℝ) (K : ℕ) : Finset (Fin (K+1) × R) :=
  {γ | lost A β K γ ≠ 0}

theorem gate_congr {A A' : ℕ → Matrix R R ℝ} {β : ℝ} {j : ℕ} (h : ∀ i ≤ j, A i = A' i) :
    gate A β j = gate A' β j := by
  rw [gate, gate, peel_congr fun i hi => h i (Nat.le_of_lt_succ hi)]

omit [DecidableEq R] in
/-- Synthesis with a Bessel system. -/
theorem synthesis {ι : Type} [Fintype ι] {w : ι → R → ℝ} (hw : Bessel w) (c : ι → ℝ) :
    ∑ ρ, (∑ γ, c γ • w γ) ρ ^ 2 ≤ ∑ γ, c γ ^ 2 := by
  have h := (op_of_bessel hw).transpose zero_le_one c
  rw [one_mul] at h
  refine le_trans (le_of_eq (sum_congr rfl fun ρ _ => ?_)) h
  congr 1
  rw [Finset.sum_apply]
  exact sum_congr rfl fun γ _ => mul_comm _ _

variable {A : ℕ → Matrix R R ℝ} {β : ℝ} {K : ℕ} (hA : ∀ j, (A j)ᵀ = A j) (hβ : 0 < β)

include hA hβ

theorem lost_bessel : Bessel (lost A β K) := bessel_of_orthogonal
  (fun γ γ' h => pick_dot hA hβ fun h' => h (by
    rw [Prod.mk.injEq] at h'
    exact Prod.ext (Fin.ext h'.1) h'.2))
  fun γ => by
    obtain h | h := pick_self hA hβ γ.1 γ.2
    · rw [lost, h, dotProduct_zero]; exact zero_le_one
    · exact h.1.le

theorem gate_transpose (j : ℕ) : (gate A β j)ᵀ = gate A β j := by
  rw [gate, transpose_sub, transpose_one, (peel_proj hA hβ _).1]

theorem gate_mul_self (j : ℕ) : gate A β j * gate A β j = gate A β j := by
  rw [gate, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul,
    (peel_proj hA hβ _).2, sub_self, sub_zero]

theorem gate_dot (j : ℕ) (z : R → ℝ) :
    ∑ ρ, (gate A β j *ᵥ z) ρ ^ 2 + ∑ ρ, (peel A β (j+1) *ᵥ z) ρ ^ 2 = ∑ ρ, z ρ ^ 2 := by
  have hP := peel_proj hA hβ (j+1)
  have h1 : (peel A β (j+1) *ᵥ z) ⬝ᵥ (peel A β (j+1) *ᵥ z) = z ⬝ᵥ (peel A β (j+1) *ᵥ z) := by
    rw [← dot_mulVec_comm hP.1, mulVec_mulVec, hP.2]
  simp only [← dot_self]
  rw [gate, sub_mulVec, one_mulVec, sub_dotProduct, dotProduct_sub, dotProduct_sub, h1,
    dotProduct_comm (_ *ᵥ z) z]
  ring

theorem gate_le (j : ℕ) (z : R → ℝ) : ∑ ρ, (gate A β j *ᵥ z) ρ ^ 2 ≤ ∑ ρ, z ρ ^ 2 := by
  have := gate_dot hA hβ j z
  have : 0 ≤ ∑ ρ, (peel A β (j+1) *ᵥ z) ρ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-- The pointwise bound of the kept rows. -/
theorem gate_form (j : ℕ) (z : R → ℝ) :
    (gate A β j *ᵥ z) ⬝ᵥ A j *ᵥ (gate A β j *ᵥ z) ≤
      β * ((gate A β j *ᵥ z) ⬝ᵥ (gate A β j *ᵥ z)) := by
  refine form_peel hA hβ ?_
  rw [gate, mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, (peel_proj hA hβ _).2, sub_self,
    zero_mulVec]

theorem gate_bound {j : ℕ} {m : R → ℝ} {l : ℝ} (hl : 0 ≤ l)
    (h : ∀ y, (y ⬝ᵥ m)^2 ≤ (y ⬝ᵥ A j *ᵥ y) * l) :
    ∑ ρ, (gate A β j *ᵥ m) ρ ^ 2 ≤ β * l := by
  set y := gate A β j *ᵥ m
  have h1 : y ⬝ᵥ m = y ⬝ᵥ y := by
    conv_rhs => rw [dot_mulVec_comm (gate_transpose hA hβ j), mulVec_mulVec, gate_mul_self hA hβ]
  have h2 := h y
  have h3 := mul_le_mul_of_nonneg_right (gate_form hA hβ j m) hl
  rw [h1] at h2
  rw [← dot_self]
  have h0 : 0 ≤ y ⬝ᵥ y := by rw [dot_self]; exact sum_nonneg fun _ _ => sq_nonneg _
  obtain h0 | h0 := h0.eq_or_lt
  · rw [← h0]; positivity
  · by_contra! h4
    nlinarith

omit hA hβ in
theorem peel_mulVec {j : ℕ} (hj : j ≤ K) (z : R → ℝ) : peel A β (j+1) *ᵥ z =
    ∑ γ : Fin (K+1) × R, (if γ.1.val ≤ j then lost A β K γ ⬝ᵥ z else 0) • lost A β K γ := by
  rw [peel_eq, sum_mulVec, Fintype.sum_prod_type]
  simp only [lost]
  rw [← Fin.sum_univ_eq_sum_range (fun l => (∑ c, vecMulVec (pick A β l c) (pick A β l c)) *ᵥ z)
    (j+1)]
  simp only [sum_vecMulVec_mulVec, ite_smul, zero_smul]
  rw [Fin.sum_univ_eq_sum_range (fun l => ∑ c, (pick A β l c ⬝ᵥ z) • pick A β l c) (j+1),
    Fin.sum_univ_eq_sum_range (fun l => ∑ c, if l ≤ j then (pick A β l c ⬝ᵥ z) • pick A β l c
      else 0) (K+1)]
  rw [← sum_subset (range_subset_range.mpr (Nat.succ_le_succ hj))]
  · refine sum_congr rfl fun l hl => sum_congr rfl fun c _ => ?_
    rw [ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hl))]
  · intro l _ hl
    refine sum_eq_zero fun c _ => ite_eq_right ?_
    rw [mem_range] at hl; omega

/-- The energy in the removed directions. -/
theorem lost_energy (E : Matrix R R ℝ) :
    ∑ γ, lost A β K γ ⬝ᵥ E *ᵥ lost A β K γ ≤ √(#(losses A β K) : ℝ) * √(total E) := by
  classical
  let W : Matrix (Fin (K+1) × R) R ℝ := Matrix.of (lost A β K)
  have h1 : ∑ γ, ∑ ρ, (E *ᵥ lost A β K γ) ρ ^ 2 ≤ total E := by
    have h2 := total_mul_right (I := R) (G := Wᵀ) (B := 1)
      (by rw [transpose_transpose]; exact op_of_bessel (lost_bessel hA hβ)) E
    rw [one_mul, ← total_transpose] at h2
    exact h2
  have h3 (γ) : lost A β K γ ⬝ᵥ E *ᵥ lost A β K γ ≤
      (if γ ∈ losses A β K then 1 else 0) * √(∑ ρ, (E *ᵥ lost A β K γ) ρ ^ 2) := by
    by_cases hγ : γ ∈ losses A β K
    · rw [ite_eq_left hγ, one_mul]
      refine Real.le_sqrt_of_sq_le ((sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_)
      refine mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _) ?_
      rw [← dot_self]
      exact (lost_bessel hA hβ).self_le γ
    · have : lost A β K γ = 0 := by simpa [losses] using hγ
      simp [this]
  refine (sum_le_sum fun γ _ => h3 γ).trans ((Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_)
  refine mul_le_mul (Real.sqrt_le_sqrt (by simp)) (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _)
  simp only [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  exact h1

/-- The number of the removed directions. -/
theorem card_losses {B : Matrix R R ℝ} (h : ∀ j ≤ K, ∀ y, y ⬝ᵥ A j *ᵥ y ≤ y ⬝ᵥ B *ᵥ y) :
    #(losses A β K) * β^(7/2:ℝ) ≤ Schatten.norm (7/2) B ^ (7/2:ℝ) := by
  classical
  refine le_trans ?_ (sum_abs_rpow_le (by norm_num) B (lost_bessel hA hβ (K := K))
    (lost_bessel hA hβ (K := K)))
  rw [← nsmul_eq_mul]
  refine (card_nsmul_le_sum _ _ _ fun γ hγ => ?_).trans
    (sum_le_univ_sum_of_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)
  refine Real.rpow_le_rpow hβ.le ?_ (by norm_num)
  obtain h1 | h1 := pick_self hA hβ γ.1 γ.2
  · exact absurd h1 (mem_filter.mp hγ).2
  · exact h1.2.trans ((h _ (Nat.le_of_lt_succ γ.1.isLt) _).trans (le_abs_self _))

omit hA hβ in
theorem gate_eq_one (h : losses A β K = ∅) {j : ℕ} (hj : j ≤ K) : gate A β j = 1 := by
  classical
  have h1 : peel A β (j+1) = 0 := by
    refine Matrix.ext_of_mulVec_single fun ρ => ?_
    rw [peel_mulVec hj, zero_mulVec]
    refine sum_eq_zero fun γ _ => ?_
    have : lost A β K γ = 0 := by
      by_contra h2
      exact notMem_empty γ (h ▸ mem_filter.mpr ⟨mem_univ _,h2⟩)
    rw [this, smul_zero]
  rw [gate, h1, sub_zero]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row
end
