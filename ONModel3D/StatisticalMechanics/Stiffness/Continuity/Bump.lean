module

public import ONModel3D.StatisticalMechanics.Stiffness.Continuity.Trig
public import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde

/-! Normalized powers of two tangential characters. They are squares of
trigonometric polynomials supported on one lattice plane, have unit integral
and are exponentially small away from their maximum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity

open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped ComplexConjugate

/-- A normal direction with two independent lattice vectors in its zero plane. -/
structure Frame where
  normal : Normal
  a : Site
  b : Site
  ht_a : normal.ht a = 0
  ht_b : normal.ht b = 0
  inj : ∀ m n m' n' : ℕ, m • a + n • b = m' • a + n' • b → m = m' ∧ n = n'

namespace Frame

variable (F : Frame) (N : ℕ)

def index : Finset (ℕ × ℕ) := Finset.range (N + 1) ×ˢ Finset.range (N + 1)

def weight (p : ℕ × ℕ) : ℝ := (N.choose p.1 * N.choose p.2 : ℝ) / N.centralBinom

def site (p : ℕ × ℕ) : Site := p.1 • F.a + p.2 • F.b

theorem ht_site (p : ℕ × ℕ) : F.normal.ht (F.site p) = 0 := by
  rw [site,map_add,map_nsmul,map_nsmul,F.ht_a,F.ht_b,smul_zero,smul_zero,add_zero]

/-- The tangential weight with maximum at the origin. -/
def bump (t : Torus) : ℝ := ‖poly (index N) (fun p => (weight N p : ℂ)) F.site t‖ ^ 2

theorem bump_nonneg (t : Torus) : 0 ≤ F.bump N t := sq_nonneg _

theorem continuous_bump : Continuous (F.bump N) := (continuous_poly _ _ _).norm.pow 2

theorem bump_sub (t u : Torus) : F.bump N (t - u) =
    ‖poly (index N) (fun p => (weight N p : ℂ) * conj (wave (F.site p) u)) F.site t‖ ^ 2 := by
  unfold bump poly
  congr 2
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [wave_sub_right]
  ring

theorem bump_eq (t : Torus) : F.bump N t =
    ‖1 + wave F.a t‖ ^ (2 * N) * ‖1 + wave F.b t‖ ^ (2 * N) / (N.centralBinom : ℝ) ^ 2 := by
  have hp : poly (index N) (fun p => (weight N p : ℂ)) F.site t =
      (1 + wave F.a t) ^ N * (1 + wave F.b t) ^ N / (N.centralBinom : ℂ) := by
    rw [add_comm 1,add_comm 1,add_pow,add_pow,Finset.sum_mul_sum,Finset.sum_div,poly,index,
      Finset.sum_product]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [site,weight,wave_add,wave_nsmul,one_pow,mul_one,Complex.ofReal_div,
      Complex.ofReal_mul,Complex.ofReal_natCast]
    ring
  rw [bump,hp,norm_div,norm_mul,norm_pow,norm_pow,Complex.norm_natCast,div_pow,mul_pow,
    ← pow_mul,← pow_mul,mul_comm N 2]

theorem wave_bump (x : Site) : (∫ t, wave x t * (F.bump N t : ℂ) ∂haar) =
    ∑ p ∈ index N, ∑ q ∈ index N, (weight N p * weight N q : ℝ) *
      (if F.site p - F.site q + x = 0 then (1:ℂ) else 0) := by
  have h := density_one.quadratic (index N) (fun p => (weight N p : ℂ)) F.site x
  simp only [mul_one] at h
  refine h.trans ?_
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [Complex.conj_ofReal,Complex.ofReal_mul]
  split_ifs <;> simp

theorem wave_bump_eq_zero {x : Site} (hx : F.normal.ht x ≠ 0) :
    (∫ t, wave x t * (F.bump N t : ℂ) ∂haar) = 0 := by
  rw [F.wave_bump]
  refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
  rw [ite_eq_right,mul_zero]
  intro h
  have hh := congrArg F.normal.ht h
  rw [map_add,map_sub,F.ht_site,F.ht_site,sub_zero,zero_add,map_zero] at hh
  exact hx hh

theorem sum_weight_sq : ∑ p ∈ index N, weight N p * weight N p = 1 := by
  have hc : (N.centralBinom : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr N.centralBinom_ne_zero
  have hs : ∑ m ∈ Finset.range (N + 1), (N.choose m : ℝ) ^ 2 = N.centralBinom := by
    exact_mod_cast (Nat.sum_range_choose_sq N)
  have he (p : ℕ × ℕ) : weight N p * weight N p =
      ((N.choose p.1 : ℝ) ^ 2 * (N.choose p.2 : ℝ) ^ 2) / (N.centralBinom : ℝ) ^ 2 := by
    unfold weight
    ring
  simp only [he]
  rw [← Finset.sum_div,index,Finset.sum_product]
  dsimp only
  rw [← Finset.sum_mul_sum,hs,← pow_two,div_self (pow_ne_zero 2 hc)]

theorem integral_bump : ∫ t, F.bump N t ∂haar = 1 := by
  have h := F.wave_bump N 0
  simp only [wave_zero,one_mul,add_zero,sub_eq_zero] at h
  have hd : ∑ p ∈ index N, ∑ q ∈ index N, ((weight N p * weight N q : ℝ) : ℂ) *
      (if F.site p = F.site q then (1:ℂ) else 0) = 1 := by
    have he : ∀ p ∈ index N, ∑ q ∈ index N, ((weight N p * weight N q : ℝ) : ℂ) *
        (if F.site p = F.site q then (1:ℂ) else 0) = ((weight N p * weight N p : ℝ) : ℂ) := by
      intro p hp
      rw [Finset.sum_eq_single_of_mem p hp,ite_eq_left rfl,mul_one]
      intro q _ hq
      rw [ite_eq_right,mul_zero]
      intro hs
      obtain ⟨h1,h2⟩ := F.inj _ _ _ _ hs
      exact hq (Prod.ext h1.symm h2.symm)
    rw [Finset.sum_congr rfl he,← Complex.ofReal_sum,sum_weight_sq,Complex.ofReal_one]
  rw [hd,integral_complex_ofReal] at h
  exact_mod_cast h

end Frame
end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity
end
