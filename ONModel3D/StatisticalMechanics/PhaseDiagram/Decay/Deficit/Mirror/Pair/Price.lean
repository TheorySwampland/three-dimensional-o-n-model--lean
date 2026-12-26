module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Pair.Shell

/-! Near pairs need no gain. Far pairs and the final signed remainder both have a summable majorant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Pair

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

variable {a e : Tag f n}

def factor (X ε : ℝ) (t : ℕ) := (8*X^ε)^4 * weight t

theorem factor_eq (X ε : ℝ) (t : ℕ) :
    factor X ε t = (8*X^ε/((t:ℝ)+1))^4 := by
  rw [factor,weight,div_pow,← mul_div_assoc,mul_one]

theorem near (hx : 1 ≤ X) (he : 0 ≤ ε) (ht : (t:ℝ) ≤ X^ε) :
    1 ≤ factor X ε t := by
  rw [factor_eq]
  exact one_le_pow₀ ((one_le_div (by positivity)).2 (by linarith [Real.one_le_rpow hx he]))

theorem dominant (hy : 1 ≤ Y) (ht : (t:ℝ)+1 ≤ 8*X^ε*Y) (ho : 4 ≤ o*m) :
    fall Y o m ≤ factor X ε t := by
  have hy₀ := zero_lt_one.trans_le hy
  rw [fall_eq hy₀,← pow_mul,factor_eq]
  refine (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hy) ho).trans ?_
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [← one_div,div_le_div_iff₀ hy₀ (by positivity),one_mul]
  exact ht

theorem last (hx : 1 ≤ X) (he : 0 ≤ ε) (ht : (t:ℝ)+1 ≤ 7*X) :
    fall X 100 2 ≤ factor X ε t := by
  refine dominant hx (ht.trans (mul_le_mul_of_nonneg_right
    (by linarith [Real.one_le_rpow hx he]) (by linarith))) (by decide)

theorem coarse (hx : 1 ≤ X) (he : 0 ≤ ε) (ht : (t:ℝ)+1 ≤ 7*X)
    (ho : 4 ≤ o) (ht' : X^ε ≤ (t:ℝ)) :
    discount X (t:ℝ) o 1 2 ≤ 2 * factor X ε t := by
  have hu := Real.one_le_rpow hx he
  have ht₀ := hu.trans ht'
  rw [discount,two_mul]
  exact add_le_add (dominant ht₀ (by nlinarith) (by omega)) (last hx he ht)

theorem fine (hx : 1 ≤ X) (he : 0 ≤ ε) (ht : (t:ℝ)+1 ≤ 7*X) (hk : 200 ≤ ε*k) :
    discount X (X^ε) k 1 2 ≤ 2 * factor X ε t :=
  (Strong.power hx (by push_cast; linarith)).trans (mul_le_mul_of_nonneg_left
    (last hx he ht) (by norm_num))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Pair
end
