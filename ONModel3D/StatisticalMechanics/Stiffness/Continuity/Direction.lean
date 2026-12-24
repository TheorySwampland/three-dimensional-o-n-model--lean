module

public import ONModel3D.StatisticalMechanics.Stiffness.Continuity.Extract
public import MaximalCorrelation.Axis

/-! The coordinate frames separate points. The characters of a face-diagonal
frame share the period that moves both coordinates of the face by half. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity

open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped ComplexConjugate

theorem index_cases {i j l : Fin 3} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (k : Fin 3) :
    k = i ∨ k = j ∨ k = l := by omega

namespace Frame

variable (i j l : Fin 3) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)

/-- The normal `i` with the tangential directions `j` and `l`. -/
def axis : Frame where
  normal := Normal.axis i
  a := Pi.single j 1
  b := Pi.single l 1
  ht_a := by simp [hij]
  ht_b := by simp [hil]
  inj m n m' n' h := by
    have h1 := congrFun h j
    have h2 := congrFun h l
    simp [hjl,hjl.symm] at h1 h2
    exact ⟨h1,h2⟩

theorem axis_single (t : Torus) (h : (axis i j l hij hil hjl).Trivial t) : t = 0 := by
  obtain ⟨h1,h2,h3⟩ := h
  refine eq_zero_of_wave fun k => ?_
  rcases index_cases hij hil hjl k with rfl | rfl | rfl
  · exact h3
  · exact h1
  · exact h2

/-- The normal `i - j` with the tangential directions `i + j` and `l`. -/
def diagonal : Frame where
  normal := Normal.diag i j hij (-1) (.inr rfl)
  a := Pi.single i 1 + Pi.single j 1
  b := Pi.single l 1
  ht_a := by simp [hij,hij.symm]
  ht_b := by simp [hil,hjl]
  inj m n m' n' h := by
    have h1 := congrFun h i
    have h2 := congrFun h l
    simp [hij,hil,hil.symm,hjl.symm] at h1 h2
    exact ⟨h1,h2⟩

/-- Half a period. -/
def half : UnitAddCircle := ((1 / 2 : ℝ) : UnitAddCircle)

theorem fourier_half : fourier 1 half = (-1 : ℂ) := by
  rw [half,fourier_coe_apply]
  have he : 2 * (Real.pi : ℂ) * Complex.I * ((1:ℤ):ℂ) * (((1 / 2 : ℝ)) : ℂ) / ((1:ℝ):ℂ) =
      Real.pi * Complex.I := by
    push_cast
    ring
  rw [he,Complex.exp_pi_mul_I]

theorem half_add_half : half + half = 0 := by
  rw [half,← AddCircle.coe_add]
  norm_num

/-- Move the two face coordinates by half a period. -/
def halfShift : Torus := fun k => if k = l then 0 else half

theorem wave_halfShift (k : Fin 3) :
    wave (Pi.single k 1) (halfShift l) = if k = l then 1 else -1 := by
  rw [wave,UnitAddTorus.mFourier_single,halfShift]
  split_ifs
  · exact fourier_eval_zero 1
  · exact fourier_half

def diagonalHalf : (diagonal i j l hij hil hjl).HalfPeriod where
  shift := halfShift l
  mark := Pi.single i 1
  trivial := by
    have hv : (Pi.single j (-1) : Site) = -Pi.single j 1 := by rw [Pi.single_neg]
    refine ⟨?_,?_,?_⟩
    · change wave (Pi.single i 1 + Pi.single j 1) _ = 1
      rw [wave_add,wave_halfShift,wave_halfShift,ite_eq_right hil,ite_eq_right hjl]
      norm_num
    · change wave (Pi.single l 1) _ = 1
      rw [wave_halfShift,ite_eq_left rfl]
    · change wave (Pi.single i 1 + Pi.single j (-1)) _ = 1
      rw [hv,wave_add,wave_neg,wave_halfShift,wave_halfShift,ite_eq_right hil,ite_eq_right hjl]
      norm_num
  mark_shift := by rw [wave_halfShift,ite_eq_right hil]
  twice := by
    funext k
    change (if k = l then 0 else half) + (if k = l then 0 else half) = 0
    split_ifs
    · exact add_zero 0
    · exact half_add_half
  only t h := by
    obtain ⟨h1,h2,h3⟩ := h
    change wave (Pi.single i 1 + Pi.single j 1) t = 1 at h1
    change wave (Pi.single l 1) t = 1 at h2
    change wave (Pi.single i 1 + Pi.single j (-1)) t = 1 at h3
    rw [wave_add] at h1
    rw [Pi.single_neg,wave_add,wave_neg] at h3
    have he : wave (Pi.single i 1) t = wave (Pi.single j 1) t := by
      calc
        _ = wave (Pi.single i 1) t * conj (wave (Pi.single j 1) t) * wave (Pi.single j 1) t := by
          rw [mul_assoc,mul_comm (conj _),wave_mul_conj,mul_one]
        _ = _ := by rw [h3,one_mul]
    rw [← he,mul_self_eq_one_iff] at h1
    rcases h1 with h1 | h1
    · left
      refine eq_zero_of_wave fun k => ?_
      rcases index_cases hij hil hjl k with rfl | rfl | rfl
      · exact h1
      · exact he.symm.trans h1
      · exact h2
    · right
      refine sub_eq_zero.mp (eq_zero_of_wave fun k => ?_)
      rw [wave_sub_right,wave_halfShift]
      rcases index_cases hij hil hjl k with rfl | rfl | rfl
      · rw [ite_eq_right hil,h1]
        norm_num
      · rw [ite_eq_right hjl,← he,h1]
        norm_num
      · rw [ite_eq_left rfl,h2]
        norm_num

end Frame
end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity
end
