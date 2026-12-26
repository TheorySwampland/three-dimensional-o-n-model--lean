module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Position.Select

/-! The two input bounds use one integer scale. A constant multiple of the number of labels makes the signed remainder summable even over the whole grid. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Estimate

open Finset

open MeasureTheory Position Sampling
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {B f n g W R k K : ℕ} {A : Layout B f} {ε b : ℝ} {r : Fin n → Fin B}
  {D : Finset (Tag f n)} {ξ : Tag f n → Site}
  {F : Finset (Fin f)} {S : Finset (Fin n)} {c : Fin 3}
  {l d J o m u q : ℕ} {s η P C L X Y : ℝ}

def fall (X : ℝ) (o m : ℕ) := X ^ (-((o:ℝ)*m))

theorem fall_nonneg (h : 0 ≤ X) (o m : ℕ) : 0 ≤ fall X o m := Real.rpow_nonneg h _

theorem fall_eq (h : 0 < X) (o m : ℕ) : fall X o m = ((X⁻¹)^o)^m := by
  rw [fall,Real.rpow_neg h.le,Real.rpow_mul_natCast h.le,Real.rpow_natCast,inv_pow,inv_pow]

theorem remainder {a : ℕ} (hx : 1 ≤ X) (ha : 1 ≤ s*a) (hl : X^s ≤ (l:ℝ)) :
    Fee.remainder l (a*m) ≤ fall X 100 m := by
  have hx₀ := zero_lt_one.trans_le hx
  have hs : 0 < X^s := by positivity
  rw [fall,Real.rpow_neg hx₀.le,Fee.remainder]
  rw [← one_div,← one_div]
  refine one_div_le_one_div_of_le (by positivity) ?_
  refine (Real.rpow_le_rpow_of_exponent_le hx
    (show ((100:ℕ):ℝ)*m ≤ s*((500*(a*m):ℕ):ℝ) from ?_)).trans ?_
  · push_cast
    nlinarith [mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α := ℝ) m)]
  · rw [Real.rpow_mul_natCast hx₀.le]
    exact pow_le_pow_left₀ hs.le hl _

theorem size (hs : Rough.Scales g W R s) (hs₀ : 0 < s)
    {a n₀ : ℕ} (ha : 4 ≤ a) (ha' : 1 ≤ s*a) (hn : 2*a ≤ n₀)
    (hm : (m:ℝ) ≤ 2*(R/W:ℝ)^s) :
    ∃ l d : ℕ, n₀ ≤ l ∧ 4*m ≤ d ∧ d ≤ l ∧ 8*⌊(W:ℝ)/(l:ℝ)^20⌋₊ ≤ g ∧
      (l:ℝ) ≤ ((n₀:ℝ)+1)*(R/W:ℝ)^s ∧ Fee.remainder l d ≤ fall (R/W:ℝ) 100 m := by
  let X := (R/W:ℝ)^s
  have hx : 1 ≤ X := Real.one_le_rpow hs.ratio hs₀.le
  let l := ⌈n₀ * X⌉₊
  have hl : n₀ * X ≤ (l:ℝ) := Nat.le_ceil _
  have hn₀ : 8 ≤ (n₀:ℝ) := by exact_mod_cast (show 8 ≤ n₀ by omega)
  have hnl : n₀ ≤ l := Nat.cast_le.1 ((le_mul_of_one_le_right (Nat.cast_nonneg _) hx).trans hl)
  have hxl : 8*X ≤ (l:ℝ) := (mul_le_mul_of_nonneg_right hn₀ (by linarith)).trans hl
  refine ⟨l,a*m,hnl,Nat.mul_le_mul_right _ ha,?_,?_,?_,
    remainder hs.ratio ha' (show (R/W:ℝ)^s ≤ (l:ℝ) from by change X ≤ _; linarith)⟩
  · have hn' : (2:ℝ)*a ≤ n₀ := by exact_mod_cast hn
    have hm' : (m:ℝ) ≤ 2*X := hm
    have he : (a:ℝ)*m ≤ n₀*X := by
      nlinarith [mul_le_mul_of_nonneg_right hn' (by linarith : 0 ≤ X),
        mul_le_mul_of_nonneg_left hm' (Nat.cast_nonneg (α := ℝ) a)]
    exact_mod_cast he.trans hl
  · have hl₁ : 1 ≤ (l:ℝ) := by linarith
    have hxl' : 8*X ≤ (l:ℝ)^20 := hxl.trans (le_self_pow₀ hl₁ (by decide))
    have hg : 8*((W:ℝ)/(l:ℝ)^20) ≤ g := by
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      calc
        _ ≤ 8*((g:ℝ)*X) := mul_le_mul_of_nonneg_left hs.gap_mul (by norm_num)
        _ ≤ _ := by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hxl' (by positivity)
    exact_mod_cast (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0 ≤ (W:ℝ)/(l:ℝ)^20))
      (by norm_num : (0:ℝ) ≤ 8)).trans hg
  · have h₄ : (l:ℝ) < n₀ * X + 1 := Nat.ceil_lt_add_one (by positivity)
    change (l:ℝ) ≤ (n₀+1) * X
    linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Estimate
end
