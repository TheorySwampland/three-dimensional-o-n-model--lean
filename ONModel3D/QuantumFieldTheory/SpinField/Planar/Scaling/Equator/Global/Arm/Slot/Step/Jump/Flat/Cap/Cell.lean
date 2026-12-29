module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Cap.Panel
import Mathlib.Tactic.Linarith

/-! # Local bounds for a cell of the sweep

Two lines represent the levels on the left and right margins
of a cell. Their positions outside those margins matter only
through a uniform bound on their deviation from the moving levels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Cap

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {b r v w l ε : ℝ} {z : ℂ}

open Buffer

variable {d : Side} {p : Pole} {c C D : ℝ}

variable {R e x y t u a δ m k : ℝ} {g : ℝ → ℝ}

variable {P Q : Line} {f : ℝ → ℝ} {U : Set ℂ}

def moved (U : Set ℂ) (f g : ℝ → ℝ) :=
  U ∩ {z | f z.re ≤ z.im ∧ z.im < g z.re}

def before (U : Set ℂ) (f : ℝ → ℝ) := U ∩ {z | z.im < f z.re}

def after (U : Set ℂ) (g : ℝ → ℝ) := U ∩ {z | g z.re ≤ z.im}

theorem window_before (hu : Sweep.Window U) (hf : Measurable f) :
    Sweep.Window (before U f) :=
  ⟨hu.measurable.inter (measurableSet_lt Complex.measurable_im (hf.comp Complex.measurable_re)),
    hu.bounded.subset inter_subset_left⟩

theorem window_after (hu : Sweep.Window U) (hg : Measurable g) :
    Sweep.Window (after U g) :=
  ⟨hu.measurable.inter (measurableSet_le (hg.comp Complex.measurable_re) Complex.measurable_im),
    hu.bounded.subset inter_subset_left⟩

theorem window_moved (hu : Sweep.Window U) (hf : Measurable f) (hg : Measurable g) :
    Sweep.Window (moved U f g) :=
  ⟨hu.measurable.inter ((measurableSet_le (hf.comp Complex.measurable_re)
    Complex.measurable_im).inter (measurableSet_lt Complex.measurable_im
    (hg.comp Complex.measurable_re))),hu.bounded.subset inter_subset_left⟩

structure Cell (U : Set ℂ) (f g : ℝ → ℝ) (P Q : Line) (a e : ℝ) : Prop where
  width : 0 < a
  positive : 0 < e
  thin : 10000*e ≤ a
  order : f ≤ g
  active : ∀ x, f x < g x → |x - P.start| ≤ a
  level : Q.start = P.start + 11*a/8
  slope : |P.slope| ≤ 200
  tilt : |Q.slope| ≤ 200
  main : P.zone (5*a/4) ⊆ U
  side : Q.zone (a/4) ⊆ U
  left : ∀ x, x - P.start ∈ Ioo (-(3*a)) (-a) → f x = P.height x ∧ g x = P.height x
  right : ∀ x, x - P.start ∈ Ioo a (3*a) → f x = Q.height x ∧ g x = Q.height x
  close : ∀ x, |x - P.start| < 2000*a → ∀ L, L = P ∨ L = Q →
    |f x - L.height x| < e ∧ |g x - L.height x| < e

namespace Cell

variable (h : Cell U f g P Q a e)
include h

theorem main_range (hz : z ∈ P.zone (5*a/4)) : |z.re - P.start| < 2000*a := by
  have hm := mul_le_mul h.slope hz.2.le (abs_nonneg _) (by norm_num)
  linarith only [P.near_re z,hz.1,hm,h.width]

theorem side_range (hz : z ∈ Q.zone (a/4)) : |z.re - P.start| < 2000*a := by
  have hm := mul_le_mul h.tilt hz.2.le (abs_nonneg _) (by norm_num)
  have hx : |z.re - Q.start| < 201*a := by
    linarith only [Q.near_re z,hz.1,hm,h.width]
  obtain ⟨hl,hr⟩ := abs_lt.mp hx
  rw [abs_lt]
  constructor <;> linarith only [hl,hr,h.level,h.width]

theorem margin {L : Line} (hl : L = P ∨ L = Q) (hz : |L.normal z| < e) :
    |L.along z - (z.re - L.start)| < a/32 := by
  have hm : |L.slope| ≤ 200 := hl.elim (fun he => he.symm ▸ h.slope) (fun he => he.symm ▸ h.tilt)
  rw [Line.along,add_sub_cancel_left,abs_mul]
  linarith only [mul_le_mul hm hz.le (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 200),h.thin,h.width]

theorem test (hz : z ∈ moved U f g) : z ∈ P.band (5*a/4) e := by
  have ha : f z.re ≤ z.im := hz.2.1
  have hb : z.im < g z.re := hz.2.2
  have hx := h.active _ (ha.trans_lt hb)
  obtain ⟨hl,hr⟩ := h.close _ (show |z.re - P.start| < 2000*a by
    linarith only [hx,h.width]) P (Or.inl rfl)
  have hy : |P.normal z| < e :=
    (P.normal_abs z).trans_lt (abs_lt.mpr
      ⟨by linarith only [(abs_lt.mp hl).1,ha],by linarith only [(abs_lt.mp hr).2,hb]⟩)
  have hu := (abs_sub_abs_le_abs_sub (P.along z) (z.re-P.start)).trans_lt
    (h.margin (Or.inl rfl) hy)
  exact ⟨⟨by linarith only [hx,hu,h.width],by linarith only [hy,h.thin,h.width]⟩,
    by linarith only [hx,hu,h.width],hy⟩

end Cell

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Cap
end
