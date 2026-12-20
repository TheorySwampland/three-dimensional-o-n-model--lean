module

public import ONModel3D.StatisticalMechanics.LeeYang.SphereIntegral
public import ONModel3D.StatisticalMechanics.LeeYang.SiteSeed
public import ONModel3D.StatisticalMechanics.LeeYang.Beam
import Mathlib.Tactic.Ring

/-! The distinguished spin coordinate has source phase `-I`.
The resulting sphere integral is the single-site polynomial at scale
one, continuity/cone-source.md, lines 48–67 and 105–113. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open MeasureTheory
open PhaseDiagram.Length (pole pole_apply)

variable {I : Type*} {N : ℕ+}

def phase (a j : Fin N) : ℂ := if j = a then -Complex.I else 1

def source (a : Fin N) (i : I) (x : Axis I N → ℝ) : SpinSpace N →ₗ[ℝ] ℂ where
  toFun z := ∑ j, phase a j * (x (some (i,j)) : ℂ) * (z j : ℂ)
  map_add' z w := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' t z := by
    simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, RingHom.id_apply,
      Complex.real_smul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem source_apply (a : Fin N) (i : I) (x : Axis I N → ℝ) (z : SpinSpace N) :
    source a i x z = ∑ j, phase a j * (x (some (i,j)) : ℂ) * (z j : ℂ) := rfl

theorem source_line (a : Fin N) (i : I) (x y : Axis I N → ℝ) (t : ℝ) (z : SpinSpace N) :
    source a i (x + t • y) z = source a i x z + (t : ℂ) * source a i y z := by
  simp only [source_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add,
    Complex.ofReal_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem source_beam (a : Fin N) (i : I) (f : I → ℝ) (j : Fin N) (z : SpinSpace N) :
    source a i (beam f j) z = phase a j * (f i : ℂ) * (z j : ℂ) := by
  rw [source_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · rw [beam_some, ite_eq_left rfl]
  · intro k _ hk
    simp [beam_some, hk]

theorem source_pole (a : Fin N) (i : I) (x : Axis I N → ℝ) (k : Fin N) :
    source a i x (pole k) = phase a k * (x (some (i,k)) : ℂ) := by
  rw [source_apply, Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
  · simp [pole_apply]
  · intro j _ hj
    simp [pole_apply, hj]

theorem source_quadratic (a : Fin N) (i : I) (x : Axis I N → ℝ) :
    -(∑ k : Fin N, source a i x (pole k)^2) =
      Complex.ofReal (MvPolynomial.eval x (quadratic a i)) := by
  have he : (∑ k ∈ Finset.univ.erase a, source a i x (pole k)^2) =
      ∑ k ∈ Finset.univ.erase a, (x (some (i,k)) : ℂ)^2 := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [source_pole, phase, ite_eq_right (Finset.mem_erase.mp hk).1, one_mul]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a), he, source_pole, phase,
    ite_eq_left rfl, mul_pow, neg_sq, Complex.I_sq, eval_quadratic]
  simp only [Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_pow]
  ring

theorem integral_siteSeed (a : Fin N) (m : ℕ) (i : I) {x : Axis I N → ℝ} (hx : x none = 1) :
    Complex.ofReal (MvPolynomial.eval x (siteSeed a m i)) =
      ∫ σ : Spin N, partialExp m 0 (source a i x σ.val) ∂sphereLaw N := by
  rw [eval_siteSeed a m i hx, integral_partialExp, source_quadratic]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div,
    Complex.ofReal_ofNat, Complex.ofReal_natCast]

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
end
