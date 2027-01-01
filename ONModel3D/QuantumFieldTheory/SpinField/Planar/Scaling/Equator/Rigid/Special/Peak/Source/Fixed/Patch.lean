module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Fixed.Bounds
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Diagonal.Probe
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Keep the patch size independent of the two sensor widths. Both
sensors may then be compared on exactly the same physical centers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Fixed

open Real Set Metric
open Motion
open Final.Raw (Tile Patch)
open QFTInfra.Foundation (Point)

variable {t s u h K A B : ℝ} {x y : Point 2}

def patch (A t s u h : ℝ) (x : Point 2) : Tile where
  t := t
  s := s
  u := u
  h := h
  center := x
  side := A
  speed := exp t * J s x u
  width := h*breadth t s x u

structure Side (K A : ℝ) : Prop where
  positive : 0 < A
  aligned : 1000*A*size K ≤ K⁻¹

theorem side (hK : 1 ≤ K) : ∃ A, Side K A := by
  have hk := zero_lt_one.trans_le hK
  have hs := zero_lt_one.trans_le (size_large hK)
  refine ⟨K⁻¹/(1000*size K),⟨by positivity,?_⟩⟩
  exact le_of_eq (by field_simp)

theorem Side.small (h : Side K A) (hk : 1 ≤ K) : 1000*A ≤ K⁻¹ :=
  (le_mul_of_one_le_right (mul_nonneg (by norm_num) h.positive.le)
    (size_large hk)).trans h.aligned

theorem Bench.patch (e : Bench K t s u x) (a : Side K A)
    (hh : h ∈ Ioc (0:ℝ) (min A (1/100))) :
    Patch (Fixed.patch A t s u h x) (Gate.scale t s u x) := by
  have h₁ := a.positive
  have h₂ := hh.1
  refine ⟨e.curvature,e.motion,⟨hh.1,hh.2.trans (min_le_right ..)⟩,
    a.positive,(a.small e.high).trans e.location.1,rfl,?_,rfl,?_⟩
  · exact (mul_le_mul_of_nonneg_left e.speed.2 (by positivity : 0 ≤ 1000*A)).trans
      (a.aligned.trans e.scale.1)
  change 1000*(h * breadth t s x u) ≤ _
  rw [← mul_assoc]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (hh.2.trans (min_le_left ..))
    (by norm_num : (0:ℝ) ≤ 1000)) e.extent (breadth_pos _ e.curvature _ e.motion.1).le
      (by positivity)).trans (a.aligned.trans e.scale.1)

theorem clear {n : ℝ} (H : WindowBound n) {P : Tile} (hh : P.h ≤ H.δ) :
    P.Clear (fun x => Cap.window n (atPoint P.s x)) := by
  intro y _ hy
  exact hh.trans (Diagonal.active_radius H hy).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Fixed
end
