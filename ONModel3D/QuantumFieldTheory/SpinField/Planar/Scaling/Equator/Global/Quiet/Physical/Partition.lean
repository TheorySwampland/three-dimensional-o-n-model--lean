module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Physical.Glue
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Physical.Pass
import Mathlib.Tactic.Linarith

/-! Use open half-planes on both sides. The two boundary lines are
included in the removed lattice set and omitted from the physical
slit. Their contribution is paid by the same wider open slit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical

open Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Price (slit)

variable {A B F G : Set ℂ} {v L : ℝ}

theorem east_window (hb : Sweep.Window B) (v : ℝ) : Sweep.Window (east B v) :=
  ⟨hb.measurable.inter (isOpen_lt continuous_const Complex.continuous_re).measurableSet,
    hb.bounded.subset inter_subset_left⟩

theorem west_window (hb : Sweep.Window B) (v : ℝ) : Sweep.Window (west B v) :=
  ⟨hb.measurable.inter (isOpen_lt Complex.continuous_re continuous_const).measurableSet,
    hb.bounded.subset inter_subset_left⟩

theorem retain_window (hb : Sweep.Window B) (v : ℝ) : Sweep.Window (retain B v) :=
  (east_window hb v).union (west_window hb v)

theorem half_gap (A B : Set ℂ) (hv : 0 < v) :
    Disjoint (closure (east A v)) (closure (west B v)) := by
  have h₁ : closure (east A v) ⊆ {z : ℂ | v ≤ z.re} :=
    closure_minimal (fun z hz => (show v < z.re from hz.2).le) (isClosed_le continuous_const Complex.continuous_re)
  have h₂ : closure (west B v) ⊆ {z : ℂ | z.re ≤ -v} :=
    closure_minimal (fun z hz => (show z.re < -v from hz.2).le) (isClosed_le Complex.continuous_re continuous_const)
  exact disjoint_left.mpr fun z hx hy =>
    (not_le_of_gt (neg_lt_self hv)) ((show v ≤ z.re from h₁ hx).trans (h₂ hy))

theorem inner_sub (B : Set ℂ) (v : ℝ) : slit B v ⊆ B \ retain B v := by
  rintro z ⟨hz,he⟩
  change |z.re| < v at he
  exact ⟨hz,fun h => h.elim (fun h => (abs_lt.mp he).2.not_gt h.2)
    (fun h => (abs_lt.mp he).1.not_gt h.2)⟩

theorem outer_sub (B : Set ℂ) (hv : 0 < v) : B \ retain B v ⊆ slit B (2*v) := by
  rintro z ⟨hz,he⟩
  have h₁ : z.re ≤ v := le_of_not_gt fun h => he (.inl ⟨hz,h⟩)
  have h₂ : -v ≤ z.re := le_of_not_gt fun h => he (.inr ⟨hz,h⟩)
  exact ⟨hz,show |z.re| < 2*v from abs_lt.mpr ⟨by linarith only [h₂,hv],by linarith only [h₁,hv]⟩⟩

theorem east_scale (hL : 0 < L) (B : Set ℂ) (v : ℝ) :
    magnify L (east B v) = east (magnify L B) (L*v) := by
  ext z
  constructor
  · rintro ⟨x,⟨hx,hv⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,show L*v < (L • x).re by
      rw [Complex.smul_re,smul_eq_mul]; exact mul_lt_mul_of_pos_left hv hL⟩
  rintro ⟨⟨x,hx,rfl⟩,hv⟩
  change L*v < (L • x).re at hv
  rw [Complex.smul_re,smul_eq_mul] at hv
  exact ⟨x,⟨hx,(mul_lt_mul_iff_right₀ hL).mp hv⟩,rfl⟩

theorem west_scale (hL : 0 < L) (B : Set ℂ) (v : ℝ) :
    magnify L (west B v) = west (magnify L B) (L*v) := by
  ext z
  constructor
  · rintro ⟨x,⟨hx,hv⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,show (L • x).re < -(L*v) by
      rw [Complex.smul_re,smul_eq_mul,← mul_neg]; exact mul_lt_mul_of_pos_left hv hL⟩
  rintro ⟨⟨x,hx,rfl⟩,hv⟩
  change (L • x).re < -(L*v) at hv
  rw [Complex.smul_re,smul_eq_mul,← mul_neg] at hv
  exact ⟨x,⟨hx,(mul_lt_mul_iff_right₀ hL).mp hv⟩,rfl⟩

theorem retain_scale (hL : 0 < L) (B : Set ℂ) (v : ℝ) :
    magnify L (retain B v) = retain (magnify L B) (L*v) := by
  rw [retain,retain,← east_scale hL,← west_scale hL]
  exact image_union ..

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical
end
