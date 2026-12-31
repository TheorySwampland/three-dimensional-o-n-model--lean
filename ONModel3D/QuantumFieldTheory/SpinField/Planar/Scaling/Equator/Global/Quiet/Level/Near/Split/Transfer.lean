module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Split.Window
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Transport the outer part through the inversion in the
radius-two sphere, using only bounded windows and limits in L¹. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Split

open Critical Filter MeasureTheory Real Set
open Critical.Interaction (radius)
open QFTInfra.Foundation (Point)
open Radial (u w z Regular)
open Mean (Functional)
open Sphere (turn factor turned)
open scoped Topology

variable {d Δ U r K : ℝ} {f : ℝ → ℝ} {x : Point 2}
    {F : Point 2 → ℝ} {a : RealTest}

theorem coefficient_bound (hd : d ∈ Icc (0:ℝ) 3)
    (h : ∀ t, |t| ≤ 1 → |f t| ≤ K ∧ |deriv f t| ≤ K)
    (hr : 1 ≤ r) : |coefficient d f r| ≤ 7*K := by
  obtain ⟨hf,hg⟩ := h _ (Radial.z_abs r)
  have hu := Radial.u_abs r
  have hz := Radial.z_abs r
  have hw := Radial.w_le r
  have hK := (abs_nonneg _).trans hf
  have h₁ : |2/r-d*(u r+z r)/2| ≤ 5 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_div,abs_div,abs_of_pos two_pos,abs_of_pos (zero_lt_one.trans_le hr),
      abs_mul,abs_of_nonneg hd.1]
    have hh : 2/r ≤ 2 := div_le_self zero_le_two hr
    have hb := (abs_add_le (u r) (z r)).trans (add_le_add hu hz)
    linarith only [hh,mul_le_mul hd.2 hb (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 3)]
  have h₂ : |u r^2/2-u r*w r| ≤ 2 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ u r^2/2),abs_mul,abs_of_pos (Radial.w_pos r)]
    linarith only [Radial.circle r,sq_nonneg (z r),hu,
      mul_le_of_le_one_right (abs_nonneg (u r)) hw]
  unfold coefficient
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul h₁ hf (abs_nonneg _) (by norm_num))
    (mul_le_mul h₂ hg (abs_nonneg _) zero_le_two)).trans_eq (by ring)

theorem clip_bound (hd : d ∈ Icc (0:ℝ) 3) (hU : 0 < U)
    (h : ∀ t, |t| ≤ 1 → |f t| ≤ K ∧ |deriv f t| ≤ K)
    (n : ℕ) (x : Point 2) :
    |clipped d U f n x| ≤ (U/4*(7*K))*Sphere.weight d x := by
  have hK := (abs_nonneg _).trans (h 0 (by norm_num)).1
  have hw := Sphere.weight_pos d x
  unfold clipped
  by_cases hx : radius x ≤ 1
  · rw [transition_far _ _ hx,zero_mul,mul_zero,zero_mul,abs_zero]
    positivity
  have hb : |Sphere.round 0 n x| ≤ 1 := by
    rw [Sphere.round_apply,Sphere.weight,neg_zero,rpow_zero,one_mul,
      abs_of_nonneg (smoothTransition.nonneg _)]
    exact smoothTransition.le_one _
  rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ U * Sphere.weight d x/4),
    abs_mul,abs_of_nonneg (transition_mem _ _).1]
  have hh := (transition_mem n (axis x)).1
  refine (mul_le_of_le_one_right (by positivity) hb).trans ?_
  exact (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg _)
    (transition_mem n (axis x)).2).trans (coefficient_bound hd h (le_of_not_ge hx)))
    (by positivity : 0 ≤ U*Sphere.weight d x/4)).trans_eq (by ring)

def incoming (d : ℝ) (F : Point 2 → ℝ) (x : Point 2) :=
  factor 0 x ^ d * F (Sphere.turn 0 x)

theorem factor_zero (x : Point 2) : factor 0 x = 4/radius x^2 := by
  simp [factor,QFTInfra.Foundation.radius,radius]

theorem zero_radius (hx : x ≠ 0) : radius (Sphere.turn 0 x) = 4/radius x := by
  have hp := Collision.radius_pos hx
  rw [Sphere.turn_affine,sub_zero,add_zero,Stress.Geometry.interaction_radius,
    Stress.Geometry.radius_smul (Sphere.factor_pos hx).le,factor_zero]
  change 4 / radius x ^ 2 * radius x = 4 / radius x
  field_simp

theorem transformed (hd : 0 < 3-Δ) (ha : HasCompactSupport ⇑a) (ho : 0 ∉ tsupport ⇑a) :
    ⇑(turned Δ 0 a) = incoming (3-Δ) a := by
  funext x
  by_cases hx : x = 0
  · rw [hx,Sphere.turned_at Δ ha ho,incoming,factor_zero]
    simp [radius,zero_rpow hd.ne']
  have hh := Sphere.turned_apply Δ ha ho (Sphere.turn_ne hx)
  rw [Sphere.turn_twice,Sphere.factor_turn hx,inv_rpow (Sphere.factor_pos hx).le,
    ← rpow_neg (Sphere.factor_pos hx).le,neg_sub] at hh
  exact hh

theorem incoming_bound (hd : 0 < d) (hK : 0 ≤ K)
    (h : ∀ x, |F x| ≤ K * Sphere.weight d x) (x : Point 2) :
    |incoming d F x| ≤ K * Sphere.weight d x := by
  by_cases hx : x = 0
  · rw [hx,incoming,factor_zero]
    have hp := (Sphere.weight_pos d 0).le
    simpa [radius,zero_rpow hd.ne'] using mul_nonneg hK hp
  have hp := (rpow_pos_of_pos (Sphere.factor_pos hx) d).le
  rw [incoming,abs_mul,abs_of_nonneg hp]
  exact (mul_le_mul_of_nonneg_left (h _) hp).trans_eq
    (by rw [mul_left_comm,mul_comm _ (Sphere.weight _ _),Sphere.weight_turn d hx])

theorem passing {p : ℕ → RealTest} (hd : 3/2 < d)
    (hb : ∀ n x, |p n x| ≤ K * Sphere.weight d x)
    (he : ∀ x, ∀ᶠ n in atTop, p n x = F x) :
    Integrable F ∧ ∀ φ : Functional, Tendsto (fun n => Mean.eval φ (p n)) atTop
      (𝓝 (Mean.eval φ F)) := by
  have hg := (Sphere.weight_integrable hd).const_mul K
  have ht : ∀ᵐ x, Tendsto (fun n => p n x) atTop (𝓝 (F x)) :=
    .of_forall fun x => tendsto_const_nhds.congr' (EventuallyEq.symm (he x))
  have hi : Integrable F := by
    refine hg.mono' (aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (p n).continuous.aestronglyMeasurable) ht) (.of_forall fun x => ?_)
    obtain ⟨n,hn⟩ := (he x).exists
    rw [← hn]
    exact hb n x
  exact ⟨hi,fun φ => Mean.dominated (f := fun n => ⇑(p n)) φ
    (fun n => hg.mono' (p n).continuous.aestronglyMeasurable (.of_forall (hb n))) hi hg hb ht⟩

theorem covers (hd : d ∈ Ioc (3/2:ℝ) 3) (hU : 0 < U) (hf : Regular f) :
    Integrable (outside d U f) ∧ Integrable (incoming d (outside d U f)) ∧
      (∀ φ : Functional, Tendsto (fun n => Mean.eval φ (test d U hf n)) atTop
        (𝓝 (Mean.eval φ (outside d U f)))) ∧
      (∀ φ : Functional, Tendsto (fun n => Mean.eval φ (incoming d (test d U hf n))) atTop
        (𝓝 (Mean.eval φ (incoming d (outside d U f))))) := by
  obtain ⟨K,hK,hk⟩ := hf.bound
  have hp : 0 < d := by linarith only [hd.1]
  let B := U/4*(7*K)
  have hb (n x) : |test d U hf n x| ≤ B * Sphere.weight d x :=
    clip_bound ⟨hp.le,hd.2⟩ hU hk n x
  obtain ⟨hi,hl⟩ := passing hd.1 hb (eventually_clipped d U f)
  let p := fun n => turned (3-d) 0 (test d U hf n)
  have he (n) : ⇑(p n) = incoming d (test d U hf n) := by
    have h := transformed (Δ := 3-d) (by linarith only [hp]) (a := test d U hf n)
      (clipped_compact _ _ _ _) (off _ _ _ _)
    rwa [sub_sub_cancel] at h
  have hb' (n x) : |p n x| ≤ B * Sphere.weight d x := by
    rw [he]
    exact incoming_bound hp (by unfold B; positivity) (hb n) x
  have he' (x) : ∀ᶠ n in atTop, p n x = incoming d (outside d U f) x := by
    filter_upwards [eventually_clipped d U f (Sphere.turn 0 x)] with n hn
    rw [he,incoming,incoming]
    exact congrArg (_ * ·) hn
  obtain ⟨hi',hl'⟩ := passing hd.1 hb' he'
  exact ⟨hi,hi',hl,fun φ => (hl' φ).congr fun n => congrArg (Mean.eval φ) (he n)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Split
end
