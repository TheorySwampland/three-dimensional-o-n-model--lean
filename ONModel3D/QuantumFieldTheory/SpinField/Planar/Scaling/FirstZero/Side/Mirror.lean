module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Side.Mirror.Form
import NonzeroQFT.HankelMirrorVolume

/-! Reflect the concentrating pair to the side containing the two fixed
windows. Its reflected square tends to zero by the double collision
at two distinct centers. The fixed windows need no mutual separation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Side

open Critical Critical.Interaction Collision Filter QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror integral_shiftProbe)
open Collision.Mirror (form point point_apply reflect reflect_involutive)
open Return (Tail)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ} {U : Tail}
  {x : Point 2} {f : ℕ → RealTest} {u v : RealTest}

private theorem radius_reflect (t : ℝ) (x y : Point 2) :
    radius (y - point t x) = radius (point t y - x) := by
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => ?_)
  simp only [Pi.sub_apply, point_apply]
  split
  · ring
  · rfl

theorem concentrates_reflect (hf : Concentrates f x) (t : ℝ) :
    Concentrates (fun n => reflect t (f n)) (point t x) := by
  constructor
  · intro n
    have hw := Mirror.window_reflect (hf.window n) t
    refine ⟨hw.1, hw.2, ?_⟩
    change (∫ y, Mirror.reflect t (f n) y) = 1
    rw [Mirror.reflect, integral_shiftProbe, (coordinateFieldMirror 0).integral_reflectTest,
      (hf.1 n).2.2]
  · have hc : Continuous (point t) :=
      (coordinateFieldMirror 0).reflect.continuous.comp (continuous_id.sub continuous_const)
    intro ε hε
    filter_upwards [hf.2 ε hε] with n hn y hy
    rw [radius_reflect]
    exact hn (point t y) (tsupport_comp_subset_preimage ⇑(f n) hc hy)

private theorem eventually_above (hf : Concentrates f x) {t : ℝ} (ht : t < x 0) :
    ∀ᶠ n in atTop, Mirror.Above t (f n) := by
  filter_upwards [hf.2 (x 0 - t) (sub_pos.mpr ht)] with n hn
  refine ⟨hf.window n, fun y hy => ?_⟩
  have he := (norm_le_pi_norm (y-x) 0).trans_lt
    ((norm_le_radius _).trans_lt (hn y (subset_tsupport _ hy)))
  rw [Pi.sub_apply, Real.norm_eq_abs] at he
  linarith only [(abs_lt.mp he).1]

private theorem pair_supported {t : ℝ} (hu : Mirror.Above t u) (hv : Mirror.Above t v) :
    Mirror.Supported t ([],[u,v]) := by
  simp [Mirror.Supported, hu, hv]

theorem above_time (h : Orbit.Sample ν S z μ Δ U) (hd : DoubleCollision μ)
    (hf : Concentrates f x) (hu : Above x 0 u) (hv : Above x 0 v) : Vanish μ f u v := by
  obtain ⟨huw,a,ha,hu'⟩ := hu
  obtain ⟨hvw,b,hb,hv'⟩ := hv
  let t := min a b
  let g := fun n => reflect t (f n)
  let Q : Mirror.Word := ([],[u,v])
  have ht : x 0 < t := lt_min ha hb
  have hy : t < point t x 0 := by
    rw [point_apply, ite_eq_left rfl]
    linarith only [ht]
  have hxy : x ≠ point t x := fun he => (ht.trans hy).ne (congrFun he 0)
  have hq : Mirror.Supported t Q := pair_supported
    ⟨huw, fun y hy => (min_le_left _ _).trans_lt (hu' y hy)⟩
    ⟨hvw, fun y hy => (min_le_right _ _).trans_lt (hv' y hy)⟩
  have hg := concentrates_reflect hf t
  have hz := (Complex.continuous_re.tendsto _).comp (hd x _ hxy f g hf hg)
  have hs := (hz.mul_const (form μ t Q Q)).sqrt
  rw [Complex.zero_re, zero_mul, Real.sqrt_zero] at hs
  refine squeeze_zero_norm' ?_ hs
  filter_upwards [eventually_above hg hy] with n hn
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  simpa only [form, Q, Function.comp_apply, g, List.map_cons, List.map_nil, List.append_nil,
    List.nil_append, reflect_involutive t (f n)] using form_cauchy h (pair_supported hn hn) hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Side
