module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Entropy.Move.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Entropy.Blaschke

/-!
# A quantitative step back along one segment

The interval of sample indices is independent of the extension length
`p`. Reversing the extension subtracts at most one observation radius.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse

open Critical NonGaussian Filter MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal IsLocalL2 IsReflectionPositiveState shift translate)
open scoped Topology

namespace Move

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open WallGate

def Curve (n p : ℕ) (M : ℝ) (F : ℤ → ℝ) : Prop :=
  ∃ P : ℂ → ℂ, DifferentiableOn ℂ P {z | 0 < z.re} ∧
    (∀ z : ℂ, 0 < z.re → ‖P z‖ ≤ M) ∧
    ∀ j : ℕ, 0 < j → P ((j : ℂ) / n) = (F ((j : ℤ) - p) : ℂ)

theorem Curve.mono {n p : ℕ} {F : ℤ → ℝ} {M M' : ℝ}
    (h : Curve n p M F) (hm : M ≤ M') : Curve n p M' F := by
  obtain ⟨P,hp,hb,he⟩ := h
  exact ⟨P,hp,fun z hz => (hb z hz).trans hm,he⟩

theorem sample_range {j n q p : ℕ} (hn : 0 < n) (hq : 3 ≤ q) (hp : p ≤ n)
    (hl : (q : ℝ) - 1 ≤ (j:ℝ) / n) (hu : (j:ℝ) / n ≤ q) :
    0 < j ∧ Range n q ((j:ℤ) - p) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hb : q*n ≤ j + n := by
    have h := (le_div_iff₀ hn').mp hl
    exact_mod_cast (show (q:ℝ) * n ≤ j + (n:ℝ) by linarith)
  have ht : j ≤ q*n := by exact_mod_cast (div_le_iff₀ hn').mp hu
  have hq' : 3*n ≤ q*n := Nat.mul_le_mul_right _ hq
  exact ⟨by omega, by constructor <;> omega⟩

def Returns (Q : ℕ) (c C : ℝ) : Prop :=
  ∀ n p q : ℕ, 0 < p → p ≤ n → 3 ≤ q → q ≤ Q →
  ∀ M H : ℝ, 0 < M → 0 ≤ H → H ≤ n →
  ∀ F : ℤ → ℝ, Curve n p M F →
    (∀ a, Range n q a → |F a| ≤ M * Real.exp (-H)) →
    |F 0| ≤ C * M * Real.exp (-(c * (p / (n:ℝ)) * H))

theorem returns (Q : ℕ) (hQ : 3 ≤ Q) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 1 ≤ C ∧ Returns Q c C := by
  obtain ⟨c,C,hc,_,hr⟩ := propagate zero_lt_one (show (1:ℝ) ≤ Q by
    exact_mod_cast (show 1 ≤ Q by omega))
  refine ⟨min c 1,max C 1,lt_min hc one_pos,min_le_right _ _,le_max_right _ _,?_⟩
  intro n p q hp hpn hq hqQ M H hM hH hHn F hF hb
  obtain ⟨P,hP,hbP,he⟩ := hF
  have hn := hp.trans_le hpn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hq' : (3:ℝ) ≤ q := by exact_mod_cast hq
  have hs : 0 < (p:ℝ)/n := div_pos (by exact_mod_cast hp) hn'
  have hs' : (p:ℝ)/n ≤ 1 := (div_le_one hn').mpr (by exact_mod_cast hpn)
  have h := hr n hn ((q:ℝ)-1) q ((p:ℝ)/n) M H (by linarith) (by linarith)
    (by exact_mod_cast hqQ) hs (by linarith) hM hH P hP hbP
  have hb' (j : ℕ) (hl : (q:ℝ)-1 ≤ (j:ℝ)/n) (hu : (j:ℝ)/n ≤ q) :
      ‖P ((j:ℂ)/n)‖ ≤ M * Real.exp (-H) := by
    obtain ⟨hj,hj'⟩ := sample_range hn hq hpn hl hu
    rw [he j hj, Complex.norm_real, Real.norm_eq_abs]
    exact hb _ hj'
  specialize h hb'
  rw [Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_natCast,he p hp,
    sub_self,Complex.norm_real,Real.norm_eq_abs,min_eq_left hHn] at h
  refine h.trans (mul_le_mul
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hM.le) ?_
    (Real.exp_pos _).le (mul_nonneg (zero_le_one.trans (le_max_right _ _)) hM.le))
  exact Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) hs.le) hH))

end Move

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse
end
