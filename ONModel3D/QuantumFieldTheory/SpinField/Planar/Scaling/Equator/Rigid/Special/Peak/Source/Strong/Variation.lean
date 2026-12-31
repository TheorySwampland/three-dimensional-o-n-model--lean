module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Model
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Choice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Interpolate on a segment at zero length. The separation threshold can be any inverse power, and the approximation error can be made arbitrarily small relative to it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong

open Filter MeasureTheory Real Set Critical NonGaussian
open Equator.Quiet.Profile.Insertion (Frame Rate Pricing PositiveSource Edge)
open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.Foundation (Point)
open Stress.Fixed (Observable)
open Cloud (Route time leg)
open scoped Topology
open Cloud (compactPair)
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (cut_zero cut_one cut_mem)
open Equator.Quiet.Profile.Primitive (Control)
open Expansion (Schedule Series Line adjusted weighted response affine)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : Ultrafilter ℕ}
    {F : ℕ → Frame} {a r x l : ℕ → ℝ} {φ : ℝ → ℝ} {H C : ℝ}

    {f g ω : Point 2 → ℝ} {y : Point 2} {M s d b σ R K J : ℝ}
    {N m : ℕ} {z : ℕ → Site}
variable {D V U v t B L ε : ℝ} {j : Site} {n : ℕ} {c : Control} {S : Frame.Shell ν ceiling c}

def Variation (A : Mixed.Table u ν (time F) (Reference.reading F a)) (φ : ℝ → ℝ)
    (H D : ℝ) (n p q : ℕ) :=
  ∃ J ≥ (1:ℝ), ∀ᶠ R : ℝ in atTop,
    ∀ {f g : Point 2 → ℝ} {y : Point 2}, Path f g H D n y →
    (R^q)⁻¹ ≤ ‖y‖ → ∀ E ≥ (1:ℝ),
    (∀ t : ℝ, |t| ≤ 1/2 →
      |compactPair A φ (affine f g (t/2)) 0 0 y - compactPair A φ f 0 0 y| ≤ E) →
    ∀ t : ℝ, |t| ≤ R⁻¹ →
      |compactPair A φ (affine f g (t/2)) 0 0 y - compactPair A φ f 0 0 y| ≤
        J*((R^p)⁻¹ + E*|t| *R)

theorem variation (h : Route u F ν a r x l C φ)
    (A : Mixed.Table u ν (time F) (Reference.reading F a))
    (hρ : ∀ i, (F i).ρ = l i ^ 2) (hd : Deformation.Drift φ)
    (hD : 1 ≤ D) (hm : Modest S.P D n) (hH : 0 ≤ H)
    (p q : ℕ) : Variation (F := F) (a := a) A φ H D n p q := by
  obtain ⟨U,_,hu⟩ := uniform h
  obtain ⟨M,hM,hb⟩ := bills h hd S hH
  let Q := charges S C U D hH
  obtain ⟨m,hm',ht⟩ := tiny Q D p (q+1)
  obtain ⟨k,hk,hk'⟩ := cost_degree Q (S.D*(M^5)^2) m (q*8)
  obtain ⟨J,hJ,hj⟩ := values k hk (one_le_pow₀ hD (n := 2))
  refine ⟨J,hJ,?_⟩
  filter_upwards [ht,hk',eventually_ge_atTop (10^8*S.T.margin),
    eventually_ge_atTop (2:ℝ)] with R h₁ h₂ h₃ h₄
  intro f g y path hy E he hf t ht'
  have hR : 1 ≤ R := by linarith only [h₄]
  have hr := zero_lt_one.trans_le hR
  have hs : (R^q)⁻¹ ∈ Ioc (0:ℝ) 1 :=
    ⟨by positivity,inv_le_one_of_one_le₀ (one_le_pow₀ hR)⟩
  have hv : (R^m)⁻¹ ∈ Ioc (0:ℝ) ((R^(q+1))⁻¹) :=
    ⟨by positivity,by simpa only [one_div] using one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hR hm')⟩
  have hz : 10^8*(S.T.margin*(R^(q+1))⁻¹) ≤ (R^q)⁻¹ := by
    rw [pow_succ R q]
    field_simp
    exact h₃
  let Y := fun t => compactPair A φ (affine f g (t/2)) 0 0 y
  have hy₀ : Y 0 = compactPair A φ f 0 0 y := by simp [Y,affine]
  have hc := model h A hρ hu hD hm hH path hv (hz.trans hs.2) (hz.trans hy)
  have h₅ : |Y 0| ≤ S.D*(M^5)^2*R^(q*8) := by
    refine (rough h A S.separate hM hb hs hy (path.test _ (Expansion.half_mem
      (by norm_num : |(0:ℝ)| ≤ 1/2)))).trans_eq ?_
    rw [pow_mul,inv_pow,div_inv_eq_mul]
    ring
  have h₆ := h₂ _ h₅
  have h₇ : R⁻¹ ∈ Ioc (0:ℝ) (1/2) := ⟨by positivity,by rw [← one_div]; gcongr⟩
  have h₈ : ∀ t : ℝ, |t| ≤ 1/2 → |Y t - Y 0| ≤ E := fun t ht => by
    rw [hy₀]; exact hf _ ht
  have hh := hj h₇ he ⟨h₁.1,h₁.2.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hR))⟩
    h₆ hc h₈ t ht'
  rw [show affine f g (0/2) = f by simp [affine],div_inv_eq_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (add_le_add h₁.2 le_rfl) (zero_le_one.trans hJ))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong
end
