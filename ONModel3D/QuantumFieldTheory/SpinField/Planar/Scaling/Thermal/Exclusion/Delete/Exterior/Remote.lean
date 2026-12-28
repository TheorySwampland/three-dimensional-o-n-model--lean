module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Bounds
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Window

/-! A finite-width distant insertion in its local coordinates. The
prediction radius is a fixed fraction of its distance from the
origin. This is the rough power used for differentiated pairings
before passing to the inverse radial coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior

open Filter MeasureTheory StatisticalMechanics
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Source (density)
open Wall (vacuum)
open scoped Topology

variable {ι κ : Type*} {l : Filter ι} {m : Filter κ} {N : ι → ℕ}
  {V : ℝ → κ → ι → Wall.Observable} {d C L s : ℝ}
open Stress.Fixed (prediction_smul)
variable {p : ℝ → κ → ι → Site} {P : ℝ × κ × ι → Wall.Pair}
  {y M a : ℝ}

/-- The point width may be chosen separately at each fixed distance.
The translation may also be rounded differently at each width. -/
structure Remote (l : Filter ι) (m : Filter κ) (N : ι → ℕ)
    (V : ℝ → κ → ι → Wall.Observable) (p : ℝ → κ → ι → Site) (d C : ℝ) : Prop where
  positive : 0 < C
  place : ∀ y : ℝ, 0 < y → ∀ᶠ ε in m,
    Tendsto (fun j => ‖p y ε j‖ / N j) l (𝓝 y)
  prepare : ∀ y : ℝ, 0 < y → ∀ δ > (0 : ℝ), ∀ᶠ ε in m,
    ∃ (a : ℝ) (X : ι → Wall.Observable), 0 < a ∧ a ≤ δ ∧
      Detection.Positive.Window l N X a d C ∧
      ∀ᶠ j in l, ∀ σ, V y ε j σ = a ^ (-d) * X j (shift (p y ε j) σ)

def steps (y : ℝ) (n : ℕ) := ⌊(y / 64) * n⌋₊

theorem Remote.place_lower (h : Remote l m N V p d C) (hn : Tendsto N l atTop) (hy : 0 < y) :
    ∀ᶠ z in m.curry l, 3 / 4 * y * N z.2 ≤ ‖p y z.1 z.2‖ := by
  refine eventually_curry_iff.mpr ?_
  filter_upwards [h.place y hy] with ε hε
  filter_upwards [hε.eventually_const_le (by linarith : 3 / 4 * y < y),
    hn.eventually (eventually_gt_atTop 0)] with j hj hn'
  exact (le_div_iff₀ (by positivity : (0 : ℝ) < N j)).mp hj

private theorem cancel_width (ha : 0 < a) (hs : 0 < s) (hy : 0 < y) (d D : ℝ) :
    s ^ d * a ^ (-d) * (D * (a / (s * y / 64)) ^ d) =
      D * 64 ^ d * y ^ (-d) := by
  rw [Real.div_rpow ha.le (by positivity),Real.div_rpow (by positivity) (by norm_num),
    Real.mul_rpow hs.le hy.le, Real.rpow_neg ha.le, Real.rpow_neg hy.le]
  field_simp

theorem Remote.local_prediction (h : Remote l m N V p d C)
    (ht : Current.BoundedTwist) (hd : 0 ≤ d) (hn : Tendsto N l atTop) :
    ∃ B > (0 : ℝ), ∀ s : ℝ, 0 < s → ∀ y : ℝ, 0 < y → ∀ᶠ z in m.curry l,
      ∃ Z : Observable, IsBoundedObservable Z ∧
        DependsOn Z (box (steps (s * y) (N z.2)) : Set Site) ∧
        (∀ σ, s ^ d * V (s * y) z.1 z.2 σ = Z (shift (p (s * y) z.1 z.2) σ)) ∧
        prediction Z (steps (s * y) (N z.2)) ≤ B * y ^ (-d) := by
  obtain ⟨D,hD,hp⟩ := Detection.Positive.full (N := N) (l := l) ht hd h.positive
  refine ⟨D * 64 ^ d,by positivity,?_⟩
  intro s hs y hy
  refine eventually_curry_iff.mpr ?_
  filter_upwards [h.prepare _ (mul_pos hs hy) (s * y / 1024) (by positivity)] with ε hε
  obtain ⟨a,X,ha,ha',hX,he⟩ := hε
  have hu := hp ha (show 16 * a ≤ s * y / 64 by linarith only [ha']) hn hX
  filter_upwards [hu,he] with j hj hv
  let c := s ^ d * a ^ (-d)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c • ⇑(X j),(IsBoundedObservable.of_continuous (X j).continuous).smul c,
    fun _ _ h => congrArg (c * ·) (hj.1 h),fun σ => ?_,?_⟩
  · rw [hv,← mul_assoc]
    rfl
  · rw [prediction_smul,abs_of_pos hc]
    exact (mul_le_mul_of_nonneg_left hj.2 hc.le).trans_eq (cancel_width ha hs hy d D)

theorem Remote.support (h : Remote l m N V p d C) (ht : Current.BoundedTwist)
    (hd : 0 ≤ d) (hn : Tendsto N l atTop) :
    ∀ y : ℝ, 0 < y → ∀ᶠ z in m.curry l,
      DependsOn (V y z.1 z.2) {x : Site | y / 2 * N z.2 ≤ ‖x‖} := by
  obtain ⟨D,_,hh⟩ := h.local_prediction ht hd hn
  intro y hy
  have ho := hh 1 one_pos y hy
  simp only [one_mul, Real.one_rpow] at ho
  filter_upwards [ho,h.place_lower hn hy] with z hz hu
  obtain ⟨Z,_,hh',he,_⟩ := hz
  intro σ τ hστ
  rw [he,he]
  apply hh'
  intro x hx
  apply hστ (p y z.1 z.2 + x)
  have hv := (Critical.mem_box_norm.mp hx).trans
    (Nat.floor_le (show 0 ≤ y / 64 * N z.2 by positivity))
  have hw := norm_sub_norm_le (p y z.1 z.2) (p y z.1 z.2 + x)
  rw [show p y z.1 z.2 - (p y z.1 z.2 + x) = -x by abel,norm_neg] at hw
  change y / 2 * N z.2 ≤ ‖p y z.1 z.2 + x‖
  linarith only [hu,hv,hw,mul_nonneg hy.le (Nat.cast_nonneg (α:=ℝ) (N z.2))]

theorem Remote.far (h : Remote l m N V p d C) (ht : Current.BoundedTwist)
    (hd : 0 ≤ d) (hn : Tendsto N l atTop) (hY : Represents l m V d P) :
    Far (limits l m) (fun z => N z.2.2) P :=
  hY.far (h.support ht hd hn)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior
end
