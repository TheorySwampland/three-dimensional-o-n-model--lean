module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Slope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Price
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Extend the estimate from the small-curvature range by the real integrated bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame)
open QFTInfra.Foundation (Point radius)
open Source.Lattice (Window)
open Source.Motion (D)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}

variable {f : ℝ → ℝ} {t u x E T R B K a : ℝ}

def price (T E B : ℝ) :=
  max 1 (max (ceiling T E B) (max (sumFactor*E)
    (max ((2*B+ceiling T E B)/(exp (-T))^(7/4:ℝ)) (2*B))))

theorem linear (h : Adjacent f T x (E*a)) (he : 0 ≤ E) (ha : 0 ≤ a)
    (hT : 0 ≤ T) (hx : T ≤ x) (hb : 0 ≤ B)
    (hf : ∀ s ∈ Icc (exp (-T)) (exp x), |f s| ≤ B*a*(1+s)) :
    Seam.Priced (price T E B*a) x f := by
  have hu := exp_le_one_iff.mpr (neg_nonpos.mpr hT)
  have hv := one_le_exp (hT.trans hx)
  have hh := h.ceiling he ha hT hx hb (hf _ ⟨le_rfl,hu.trans hv⟩)
  let P := price T E B
  have hp : 1 ≤ P := le_max_left ..
  have h₀ : 0 ≤ P := zero_le_one.trans hp
  have h₁ : ceiling T E B ≤ P := (le_max_left ..).trans (le_max_right ..)
  have h₂ : sumFactor*E ≤ P := (le_max_left ..).trans
    ((le_max_right ..).trans (le_max_right ..))
  have h₃ : max ((2*B+ceiling T E B)/(exp (-T))^(7/4:ℝ)) (2*B) ≤ P :=
    (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
  refine ⟨0,slope f x,by rw [abs_zero]; exact mul_nonneg h₀ ha,
    hh.trans (mul_le_mul_of_nonneg_right h₁ ha),?_,?_⟩
  · intro s hs
    rw [zero_add]
    have hs' := (exp_pos _).trans_le hs.1
    rcases le_total s (exp (-T)) with h₄|h₄
    · exact (h.estimate he ha ⟨hs.1,h₄⟩).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h₂ ha) (by positivity))
    have hi := hf s ⟨h₄,hs.2.trans hv⟩
    have hg := (div_le_iff₀ (by positivity : 0 < (exp (-T))^(7/4:ℝ))).mp
      ((le_max_left ..).trans h₃)
    have hr := hg.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow (exp_pos _).le h₄
      (by norm_num)) h₀)
    refine (abs_sub ..).trans ?_
    rw [abs_mul,abs_of_pos hs']
    have hm := mul_le_of_le_one_right (abs_nonneg (slope f x)) hs.2
    change _ ≤ P*a*s^(7/4:ℝ)
    linarith only [hi,hm,hh,mul_le_mul_of_nonneg_right hr ha,
      mul_le_mul_of_nonneg_left hs.2 (mul_nonneg hb ha)]
  intro s hs
  exact (hf s ⟨hu.trans hs.1,hs.2⟩).trans ((mul_le_mul_of_nonneg_left
    (add_le_add hs.1 (le_refl s)) (mul_nonneg hb ha)).trans ((le_of_eq (by ring :
      B*a*(s+s) = 2*B*a*s)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((le_max_right ..).trans h₃) ha) (zero_le_one.trans hs.1))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay
end
