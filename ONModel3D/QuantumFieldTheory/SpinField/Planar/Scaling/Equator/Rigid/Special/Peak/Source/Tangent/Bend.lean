module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tangent.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tangent.Affine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Split an arbitrary secant into its source and length parts.
The optical variation may be taken at the perturbed source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tangent

open Filter MeasureTheory Real Set Stress.Fixed Cloud
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame)
open Expansion (affine Sites Along nearby)
open Critical
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {B C κ : ℝ}
    {u : Ultrafilter ℕ} {F : ℕ → Frame}
    {a r x l v w δ : ℕ → ℝ} {φ : ℝ → ℝ} {z : ℕ → Site}
    {f g b ω : ℕ → Point 2 → ℝ} {y : Point 2} {p q D L : Point 2 → ℝ}

theorem moving_varies {y : ℕ → Point 2} (hf : Varies u f y) (hg : Varies u g y)
    (hd : Tendsto δ u (𝓝 0)) :
    Varies u (fun i => affine (f i) (g i) (δ i)) y := by
  obtain ⟨_,ha,_,hH,_,hb,hh⟩ := nearby hf hg
  refine ⟨_,ha,_,hH,_,hb,?_⟩
  filter_upwards [hh,hd.abs.eventually_le_const (by norm_num : |(0:ℝ)| < 1)] with i hi hi'
  exact hi _ hi'

theorem moving_base (hf : Along u F z B f g p q) (hd : Tendsto δ u (𝓝 0)) :
    Base u F z B (fun i => affine (f i) (g i) (δ i)) p := by
  refine ⟨?_,?_,moving_varies hf.zero hf.shift hd,moving_varies hf.endpoint hf.change hd⟩
  · filter_upwards [hf.positive,hd.abs.eventually_le_const (by norm_num : |(0:ℝ)| < 1)] with i hi hi'
    exact hi _ hi'
  intro z' y' hy
  have he := (hf.start _ _ hy).add (hd.mul (hf.direction _ _ hy))
  rw [zero_mul,add_zero] at he
  exact he

theorem total (h : Route u F ν a r x l C φ)
    (A : Mixed.Table u ν (time F) (Reference.reading F a))
    (hs : Sites u F l v w z ω y L) (hk : 0 < κ)
    (hf : Along u F z B f ((2*κ) • g) p ((2*κ) • q))
    (hb : Trace u F z b y D) (hδ : Tendsto δ u (𝓝 0)) (he : ∀ᶠ i in u, δ i ≠ 0) :
    Tendsto (fun i => ((F i).pair (v i) (w i) (z i) (affine (f i) (g i) (δ i)) (swing ω b δ i)/a i^2 -
      (F i).pair (v i) (w i) (z i) (f i) (ω i)/a i^2)/δ i)
      u (𝓝 (change A φ p q L y + optical A φ p L D y)) := by
  have ht := hδ.div_const (2*κ)
  rw [zero_div] at ht
  have hm := moving_base hf ht
  have hv : (fun i => affine (f i) (((2*κ) • g) i) (δ i/(2*κ))) =
      (fun i => affine (f i) (g i) (δ i)) := by
    funext i
    rw [affine,Pi.smul_apply,smul_smul,div_mul_cancel₀ _ (by positivity)]
    rfl
  rw [hv] at hm
  refine ((curve_limit h A hs hk hf hδ he).add (motion h A hs hm hb hδ he)).congr fun i => ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tangent
end
