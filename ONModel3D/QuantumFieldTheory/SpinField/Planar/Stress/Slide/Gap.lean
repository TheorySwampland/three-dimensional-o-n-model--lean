module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slide.Section

/-!
# The two margins for a fixed finite support

At large difference order every fixed support fits in the transverse
sampling scale. The required retreat per step is an absolute integer
multiple of the chosen length, independent of the support diameter.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell.Slide

open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal IsLocalL2 IsReflectionPositiveState translate
  shift incr shift_zero shift_shift shift_sub shift_incr)
open Filter

def ratioCost : ℕ := 128 * (2 * scale + 2)

theorem ratioCost_pos : 0 < ratioCost := by unfold ratioCost; positivity

variable {A : Set Site} {i k : Fin 3} {h : ℤ} {d p m : ℕ}

theorem width_pos (hm : 0 < m) (hd : 0 < d) : 0 < width m d := by
  unfold width
  positivity

theorem transverse_bound (hA : A.Finite) (k : Fin 3) (hd : 0 < d) :
    ∀ᶠ m in atTop, ∀ x ∈ A, |x k| ≤ (width m d : ℤ) := by
  refine (eventually_all_finite hA).mpr fun x _ => ?_
  filter_upwards [eventually_ge_atTop (x k).natAbs] with m hm
  have h : m ≤ width m d :=
    (Nat.le_mul_of_pos_right m hd).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 128))
  exact (Int.abs_eq_natAbs _).le.trans (by exact_mod_cast hm.trans h)

private theorem retreat (m : ℕ) (hp : ratioCost * d ≤ p) :
    (2 * (scale : ℤ) + 2) * width m d ≤ (m : ℤ) * p := by
  have h : (2 * scale + 2) * width m d ≤ m * p := by
    rw [width,show (2 * scale + 2) * (128 * (m * d)) = m * (ratioCost * d) by
      unfold ratioCost
      ring]
    exact Nat.mul_le_mul_left _ hp
  exact_mod_cast h

theorem fit_reflected (hik : i ≠ k) (hA : A ⊆ upper i h)
    (hp : ratioCost * d ≤ p) (hm : ∀ x ∈ A, |x k| ≤ (width m d : ℤ)) :
    Fits hik (width m d) A
      ((Normal.axis i).mirror (2 * (h - m * (p : ℤ))) '' A) := by
  have hret := retreat m hp
  have hS : 0 ≤ (width m d : ℤ) := by positivity
  have hT : 0 ≤ (m : ℤ) * p := by positivity
  rintro (_ | _)
  · refine ⟨2*h - 3 * width m d,?_,?_⟩
    · intro x hx
      have hx' : h ≤ x i := hA hx
      rw [plane,Normal.axis_ht]
      linarith only [hx',hS]
    · rintro _ ⟨x,hx,rfl⟩
      have hx' : h ≤ x i := hA hx
      rw [plane,Normal.axis_ht,Normal.axis_mirror,
        QFTInfra.LatticeMaximalCorrelation.axisReflection,Function.update_self]
      linarith only [hx',hret,hS,hT]
  · refine ⟨h - 3 * width m d,?_,?_⟩
    · intro x hx
      have hx' : h ≤ x i := hA hx
      rw [plane,Normal.diag_ht,one_mul]
      linarith only [hx',(abs_le.mp (hm x hx)).1]
    · rintro _ ⟨x,hx,rfl⟩
      have hx' : h ≤ x i := hA hx
      rw [plane,Normal.diag_ht,Normal.axis_mirror,
        QFTInfra.LatticeMaximalCorrelation.axisReflection,Function.update_self,
        Function.update_of_ne hik.symm,one_mul]
      linarith only [hx',hret,(abs_le.mp (hm x hx)).2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell.Slide
end
