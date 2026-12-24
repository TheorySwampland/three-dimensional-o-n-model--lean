module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum.Average
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum.Sieve
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum.Cycle
import Mathlib.Tactic.Positivity

/-! Averages of finite sums of plane waves over a common period, and the
finite Fourier transform on a cycle, center/predict.md, lines 56–80. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum

open scoped ComplexConjugate

/-- The plane wave with the given frequency. -/
def plane (ω : Fin 3 → ℝ) (x : Site) : ℂ := phase (∑ k, ω k * x k)

theorem plane_add (ω : Fin 3 → ℝ) (x y : Site) : plane ω (x + y) = plane ω x * plane ω y := by
  rw [plane,plane,plane,← phase_add,← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Pi.add_apply,Int.cast_add,mul_add]

theorem norm_plane (ω : Fin 3 → ℝ) (x : Site) : ‖plane ω x‖ = 1 := norm_phase _

theorem plane_mul_conj (ω : Fin 3 → ℝ) (x : Site) : plane ω x * conj (plane ω x) = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_plane,one_pow,Complex.ofReal_one]

section Orthogonal

variable {P : ℕ} {ι : Type*} {S : Finset ι} {ω : ι → Fin 3 → ℝ}

theorem average_character (hP : 0 < P) {χ : Site → ℂ} (ha : ∀ x y, χ (x + y) = χ x * χ y)
    (hp : ∀ z : Site, χ ((P : ℤ) • z) = 1) {v : Site} (hv : χ v ≠ 1) (c : ℂ) :
    average P (fun x => (c * χ x).re) = 0 := by
  have h (c : ℂ) : average P (fun x => (c * χ x).re) =
      average P (fun x => (c * χ v * χ x).re) := by
    have hF : Periodic P fun x => (c * χ x).re := fun x z => by
      change (c * χ (x + (P : ℤ) • z)).re = (c * χ x).re
      rw [ha,hp,mul_one]
    rw [← average_shift hP hF v]
    congr 1
    funext x
    rw [ha]
    ring_nf
  have hc : 1 - χ v ≠ 0 := sub_ne_zero.mpr hv.symm
  have h1 := h (c / (1 - χ v))
  have h2 : average P (fun x => (c / (1 - χ v) * χ x).re) -
      average P (fun x => (c / (1 - χ v) * χ v * χ x).re) = average P (fun x => (c * χ x).re) := by
    unfold average
    rw [← sub_div,← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Complex.sub_re]
    congr 1
    field_simp
  rw [← h2,h1,sub_self]

/-- The mean square of a sum of distinct plane waves. -/
theorem average_plane (hP : 0 < P) (hp : ∀ a ∈ S, ∀ z : Site, plane (ω a) ((P : ℤ) • z) = 1)
    (hd : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∃ v, plane (ω a) v ≠ plane (ω b) v) (c : ι → ℂ) :
    average P (fun x => ‖∑ a ∈ S, c a * plane (ω a) x‖^2) = ∑ a ∈ S, ‖c a‖^2 := by
  classical
  have he (x : Site) : ‖∑ a ∈ S, c a * plane (ω a) x‖^2 = ∑ a ∈ S, ∑ b ∈ S,
      (c a * conj (c b) * (plane (ω a) x * conj (plane (ω b) x))).re := by
    have h : ((‖∑ a ∈ S, c a * plane (ω a) x‖^2 : ℝ) : ℂ) = ∑ a ∈ S, ∑ b ∈ S,
        c a * conj (c b) * (plane (ω a) x * conj (plane (ω b) x)) := by
      rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,map_sum,Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [map_mul]
      ring
    have h' := congrArg Complex.re h
    simpa only [Complex.ofReal_re,Complex.re_sum] using h'
  simp only [he]
  rw [average_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [average_sum,Finset.sum_eq_single_of_mem a ha]
  · simp only [plane_mul_conj,mul_one]
    rw [average_const hP,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  · intro b hb hab
    obtain ⟨v,hv⟩ := hd a ha b hb hab.symm
    refine average_character (χ := fun x => plane (ω a) x * conj (plane (ω b) x)) hP
      (fun x y => ?_) (fun z => ?_) (v := v) (fun h => hv ?_) _
    · simp only [plane_add,map_mul]
      ring
    · simp only [hp a ha z,hp b hb z,map_one,mul_one]
    · calc plane (ω a) v = plane (ω a) v * conj (plane (ω b) v) * plane (ω b) v := by
            rw [mul_assoc,mul_comm (conj _),plane_mul_conj,mul_one]
        _ = plane (ω b) v := by rw [h,one_mul]

end Orthogonal

section Cycle

variable {L : ℕ} [NeZero L]

/-- The representative in the half-open interval around zero of a frequency. -/
def angle (k : ZMod L) : ℝ := 2 * Real.pi * k.valMinAbs / L

theorem wind_phase (k : ZMod L) (x : ℤ) : wind k (x : ZMod L) = phase (x * angle k) := by
  have h : k * (x : ZMod L) = ((k.valMinAbs * x : ℤ) : ZMod L) := by
    rw [Int.cast_mul,ZMod.coe_valMinAbs]
  rw [wind,h,ZMod.stdAddChar_coe,phase,angle]
  congr 1
  push_cast
  ring

theorem abs_angle_le (k : ZMod L) : |angle k| ≤ Real.pi := by
  have hL : (0:ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have h : (k.valMinAbs.natAbs : ℝ) * 2 ≤ L := by
    have h' := ZMod.natAbs_valMinAbs_le k
    have h2 : k.valMinAbs.natAbs * 2 ≤ L := by omega
    exact_mod_cast h2
  have h1 : |angle k| = 2 * Real.pi * k.valMinAbs.natAbs / L := by
    rw [angle,abs_div,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi),
      Nat.abs_cast,Nat.cast_natAbs,Int.cast_abs]
  rw [h1,div_le_iff₀ hL]
  nlinarith [Real.pi_pos]

/-- The coefficients of a function on the cycle. -/
def coefficient (f : ZMod L → ℂ) (k : ZMod L) : ℂ := (∑ y, f y * conj (wind k y)) / L

theorem fourier_inversion (f : ZMod L → ℂ) (x : ZMod L) :
    f x = ∑ k, coefficient f k * wind k x := by
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have h (k : ZMod L) : coefficient f k * wind k x = (∑ y, f y * wind k (x - y)) / L := by
    rw [coefficient,div_mul_eq_mul_div,Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [sub_eq_add_neg,wind_add,wind_neg]
    ring
  simp only [h]
  rw [← Finset.sum_div,Finset.sum_comm]
  simp only [← Finset.mul_sum,sum_wind]
  rw [Finset.sum_eq_single x]
  · rw [sub_self,ite_eq_left rfl,mul_div_cancel_right₀ _ hL]
  · intro y _ hy
    rw [ite_eq_right (sub_ne_zero.mpr hy.symm),mul_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem sum_coefficient (f : ZMod L → ℂ) :
    ∑ k, ‖coefficient f k‖^2 = (∑ x, ‖f x‖^2) / L := by
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have h : ((∑ k, ‖coefficient f k‖^2 : ℝ) : ℂ) = (((∑ x, ‖f x‖^2) / L : ℝ) : ℂ) := by
    have h1 (z : ℂ) : ((‖z‖^2 : ℝ) : ℂ) = z * conj z := by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
    rw [Complex.ofReal_sum,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_natCast]
    simp only [h1]
    have h2 (k : ZMod L) : coefficient f k * conj (coefficient f k) =
        ∑ x, (coefficient f k * wind k x) * conj (f x) / L := by
      conv_lhs => rw [coefficient.eq_def f k]
      rw [map_div₀,map_sum,Complex.conj_natCast,← mul_div_assoc,Finset.mul_sum,Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_mul,Complex.conj_conj,coefficient]
      ring
    simp only [h2]
    rw [Finset.sum_comm,Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_div,← Finset.sum_mul,← fourier_inversion]
  exact_mod_cast h

end Cycle

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum
end
