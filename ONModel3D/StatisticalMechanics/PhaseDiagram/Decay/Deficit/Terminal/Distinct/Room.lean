module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Portion
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Distinct.Line

/-! Enlargements for common translations and for moving the zero-field table back to the mirror. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Distinct

open Finset

variable {s w A : ℝ} {R r d : ℕ} {p : ℤ} {x : Site}
  {J : Type} [DecidableEq J] {T : Finset J} {a : J}

/-- A common domain on which the highest difference will be estimated. -/
def inside (A : ℝ) (R r : ℕ) (p : ℤ) : Finset Site :=
  front₀ p (2 * depth A R r) (R/2) R

/-- The domain for individual factors after distributing common differences. -/
def outside (A : ℝ) (R r : ℕ) (p : ℤ) : Finset Site :=
  front₀ p (2 * depth A R r) R R

theorem scale_gap (h : Region s w A R r p) :
    (depth A R r:ℝ) ≤ length A R r := by
  have h₁ : (216:ℝ) ≤ r := by exact_mod_cast h.large
  have h₂ : (2:ℝ) ≤ length A R r :=
    le_trans (by nlinarith only [h₁] : (2:ℝ) ≤ (r:ℝ)^2) h.length_lower
  linarith [h.gap_small,(depth_bounds (A := A) (R := R) (r := r)).2]

theorem inside_slot (h : Region s w A R r p) (hr : r ≤ depth A R r)
    (hx : x ∈ portion (slab s w R) A R r p T a) (hd : d ≤ depth A R r) :
    slide (2*d) x ∈ inside A R r p := by
  have hx' := portion_forward _ hx
  have hf := h.front hx'
  obtain ⟨hx,hg,-⟩ := mem_filter.mp hx'
  have hl : p + 2*(depth A R r:ℤ) ≤ x 0 := by
    have he : (2:ℝ) ≤ depth A R r := by exact_mod_cast (show 2 ≤ depth A R r by
      have := h.large; omega)
    exact_mod_cast (show (p:ℝ) + 2*(depth A R r:ℝ) ≤ x 0 by
      linarith [(depth_bounds (A := A) (R := R) (r := r)).2])
  have hu : 2*(x 0 + 2*(d:ℤ)) ≤ 2*p + R := by
    have h₀ := plane_min (by linarith [h.height]) h.order h.plane
    have h₁ : (x 0:ℝ) ≤ w*R := (mem_slab.mp hx).2.2.1
    have h₂ := mul_le_mul_of_nonneg_right h.width (Nat.cast_nonneg (α := ℝ) R)
    have h₃ := (Nat.cast_le (α := ℝ)).mpr hd
    exact_mod_cast (show 2*((x 0:ℝ)+2*d) ≤ 2*p+R by
      linarith [scale_gap h,h.length_upper,h.length_one])
  simp only [inside,mem_front₀,slide,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  omega

theorem zone_slot (h : Region s w A R r p) (hr : r ≤ depth A R r)
    (hx : x ∈ portion (slab s w R) A R r p T a) (hd : d ≤ depth A R r) :
    slide (2*d) x ∈ zone A R r p (a ∈ T) := by
  classical
  have hi := mem_front₀.mp (inside_slot h hr hx hd)
  have hz := h.zone_mem a hx
  simp only [zone,mem_filter] at hz ⊢
  have hh : x 0 ≤ slide (2*d) x 0 := le_add_of_nonneg_right (by positivity)
  have hh' : (x 0:ℝ) ≤ slide (2*d) x 0 := by exact_mod_cast hh
  refine ⟨mem_front₀.mpr (by omega),hz.2.1,hz.2.2.1,hz.2.2.2.1.trans hh',?_⟩
  by_cases ha : a ∈ T
  · rw [ite_eq_left ha]
    exact (show (p:ℝ) + 2 * length A R r ≤ x 0 by
      simpa only [ite_eq_left ha] using hz.2.2.2.2).trans hh'
  · rw [ite_eq_right ha]
    rw [portion,ite_eq_right ha] at hx
    have h₁ := (Nat.cast_le (α := ℝ)).mpr hd
    change ((x 0 + 2*(d:ℤ):ℤ):ℝ) ≤ _
    push_cast
    linarith [scale_gap h,(mem_filter.mp hx).2]

theorem outside_slot (h : Region s w A R r p) (hd : d ≤ r)
    (hx : x ∈ inside A R r p) : slide (2*d) x ∈ outside A R r p := by
  have hm : 4*r ≤ R := by
    have hr : (1:ℝ) ≤ r := h.order'
    exact_mod_cast (show (4:ℝ)*r ≤ R by nlinarith [h.length_lower,h.length_upper])
  have hi := mem_front₀.mp hx
  simp only [outside,mem_front₀,slide,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  omega

theorem back_slot (hd : d ≤ depth A R r)
    (hx : x ∈ outside A R r p) : slide (-d) x ∈ front₀ p (depth A R r) R R := by
  have ho := mem_front₀.mp hx
  simp only [mem_front₀,slide,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  omega

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Distinct
end
