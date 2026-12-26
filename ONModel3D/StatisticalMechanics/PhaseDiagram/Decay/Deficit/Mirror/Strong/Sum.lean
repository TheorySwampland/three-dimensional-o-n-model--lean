module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Strong.Discount

/-! The full grid count is harmless after the strong insertion gain, including the exceptional layer heights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Strong

open Finset

open MeasureTheory Position Sampling
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {B f n g W R k K : ℕ} {A : Layout B f} {ε b : ℝ} {r : Fin n → Fin B}
  {D : Finset (Tag f n)} {ξ : Tag f n → Site}
  {F : Finset (Fin f)} {S : Finset (Fin n)} {c : Fin 3}
  {l d J o m u q : ℕ} {s η P C L X Y : ℝ}

open Estimate Resample
variable {τ : ℝ} {t : ℕ}

theorem grid_card (hs : Rough.Scales g W R s) (A : Layout B f) (D : Finset (Tag f n)) :
    (#(grids A R W D):ℝ) ≤ (196 * (R/W:ℝ)^3)^#D := by
  have h₁ : (#(grids A R W D):ℝ) = ∏ a ∈ D, (#(grid A R W a):ℝ) := by
    simpa [grids] using Box.sample_product (grid A R W) D (fun _ _ => (1:ℝ))
  rw [h₁,← prod_const]
  refine prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun a _ => (hs.grid A a).trans ?_
  rw [show 3 = 2+1 from rfl,pow_succ _ 2,← mul_assoc 196 ((R/W:ℝ)^2) (R/W:ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  split
  · exact le_rfl
  · exact hs.ratio

def tiny (P X : ℝ) (m : ℕ) := (392*P)^m * X^(-(m:ℝ))

theorem grid_power (hX : 1 ≤ X) (hP : 1 ≤ P) (hm : 0 < m)
    (hs : s ≤ 0.0001) (he : ε ≤ 1) (hη : η ≤ 1) :
    (196 * X^3)^m * (value P X s ε η m * (2*fall X 100 m)) ≤ tiny P X m := by
  have hx := zero_lt_one.trans_le hX
  have hv := value_nonneg (zero_le_one.trans hP) hx.le s ε η m
  have hf := fall_nonneg hx.le 100 m
  have ht : (2:ℝ) ≤ 2^m := le_self_pow₀ (by norm_num) hm.ne'
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ht hf) hv) (by positivity)).trans ?_
  have he' : ((3:ℝ)+exponent s ε η)*(m:ℝ) + -(((100:ℕ):ℝ)*m) ≤ -(m:ℝ) := by
    have h₁ : 3+exponent s ε η ≤ 99 := by unfold exponent; linarith
    push_cast
    linarith [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α := ℝ) m)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hX he') (show (0:ℝ) ≤ (392*P)^m by positivity))
  rw [value,fall, Real.rpow_add hx _ (-(_*_)), Real.rpow_mul_natCast hx.le,
    Real.rpow_add hx 3,Real.rpow_ofNat,show (392:ℝ) = 196*2 by norm_num]
  simp only [mul_pow]
  ring

theorem collect (h : Bounds A i j ν R g W k K o P b s ε η r D)
    (hm : 0 < #D) (hs : s ≤ 0.0001) (he : ε ≤ 1) (hη : η ≤ 1)
    {Z : Finset (Tag f n → Site)} (hz : Z ⊆ grids A R W D)
    (hb : ∀ ξ ∈ Z, |slice A i j ν R K W r D ξ| ≤
      value P (R/W:ℝ) s ε η #D * (2*fall (R/W:ℝ) 100 #D)) :
    |∑ ξ ∈ Z, slice A i j ν R K W r D ξ| ≤ tiny P (R/W:ℝ) #D := by
  have hx := h.scales.ratio
  have hv := value_nonneg (zero_le_one.trans h.one) (zero_le_one.trans hx) s ε η #D
  have hf := fall_nonneg (zero_le_one.trans hx) 100 #D
  refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum hb)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right ((Nat.cast_le.2 (card_le_card hz)).trans (grid_card h.scales A D))
    (by positivity)).trans (grid_power hx h.one hm hs he hη)

theorem sparse (h : Bounds A i j ν R g W k K o P b s ε η r D)
    (hs : s ≤ 0.0001) (he : ε ≤ 1) (hη : η ≤ 1)
    (ht : 100*q*#(D ∩ A.except n) < #D) (hu : 24*(room K b:ℝ) ≤ (R/W:ℝ)^τ)
    (h₁ : 800*(q:ℝ) ≤ τ*o) (h₂ : 800*(q:ℝ) ≤ ε*k) :
    |A.sparse i j ν R K W r D τ q| ≤ tiny P (R/W:ℝ) #D := by
  rw [sparse_sum h.good h.scales.w_one]
  exact collect h (by omega) hs he hη (filter_subset _ _)
    (fun _ hξ => selected h ht (mem_filter.1 hξ).2 hu h₁ h₂)

theorem alone (h : Bounds A i j ν R g W k K o P b s ε η r D)
    (hs : s ≤ 0.0001) (he : ε ≤ 1) (hη : η ≤ 1)
    (hm : #D ≤ 2) (ht : 200 ≤ ε*k) {e : Fin f} (hl : Alone A K r D e) :
    |A.block i j ν R K r D| ≤ tiny P (R/W:ℝ) #D := by
  rw [block_sum h.good h.scales.w_one]
  exact collect h (card_pos.2 ⟨_,hl.inside⟩) hs he hη subset_rfl (fun ξ _ => lone h hm ht hl ξ)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Strong
end
