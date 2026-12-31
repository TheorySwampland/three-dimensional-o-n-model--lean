module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Tail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A constant added to all optical lengths commutes with chart changes. Moving the second point back to a bounded disk therefore leaves the source amplitude as a common prefactor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong.Weak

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
open QFTInfra.Foundation (radius)
open Stress.Geometry (radius_pos)
open Motion (LengthPair)
open Motion (unitField roundLog)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : Ultrafilter ℕ}
    {F : ℕ → Frame} {a r x l : ℕ → ℝ} {φ : ℝ → ℝ} {H C : ℝ}

    {f g ω : Point 2 → ℝ} {y : Point 2} {M s d b σ R K J : ℝ}
    {N m : ℕ} {z : ℕ → Site}
variable {D V U v t B L ε : ℝ} {j : Site} {n : ℕ} {c : Control} {S : Frame.Shell ν ceiling c}
variable {k p q : ℕ} {η T : ℝ} {P : LengthPair}
variable {w : Point 2 → ℝ}

def offset (ω : Point 2 → ℝ) (s : ℝ) (x : Point 2) := ω x + s

def shifted (P : LengthPair) (s : ℝ) : LengthPair :=
  fun ω => P (offset ω s)

theorem carry (h : Dilates P) (s : ℝ) : Dilates (shifted P s) := by
  intro t p v L M hL he
  apply h t p v (offset L s) (offset M s)
  · rw [Motion.Round,show offset L s - Motion.base = (L-Motion.base)+(fun _ => s) by
      funext x; simp [offset]; ring]
    exact Motion.SmoothTest.add hL (Motion.SmoothTest.const s)
  intro x hx
  rw [offset,he x hx,offset]
  ring

theorem translate (A : Mixed.Table u ν (time F) (Reference.reading F a))
    (hT : 0 < T) (hd : 0 < d) (ω : Point 2 → ℝ) :
    shifted (Optics.result A φ d) (-(log T/d)) ω =
      compactPair A φ (T • Optics.intensity d ω) (offset ω (-(log T/d))) := by
  have hh : Optics.intensity d (offset ω (-(log T/d))) = T • Optics.intensity d ω := by
    funext p
    rw [Optics.intensity,offset,Pi.smul_apply,smul_eq_mul,Optics.intensity,
      show -d*(ω p + -(log T/d)) = log T + -d*ω p by field_simp; ring,
      exp_add,exp_log hT]
  rw [shifted,Optics.result,hh]

theorem pivot (A : Mixed.Table u ν (time F) (Reference.reading F a))
    (hc : Dilates (Optics.result A φ d)) (hd : 0 < d) (hy : y ≠ 0) :
    ∃ p z : Point 2, radius p ≤ 2 ∧ radius z ≤ 2 ∧ z ≠ 0 ∧ radius z ≤ radius y ∧
    min (radius y) 1 / 2 ≤ radius z ∧ ∀ T > (0:ℝ),
      constantKernel (unitField (Optics.result A φ d) d) T y - vacuum U y =
        (radius z / radius y)^6 *
        (compactPair A φ (T • density d 1 p) (offset (logSize 1 p) (-(log T/d))) 0 z -
          vacuum U z) := by
  let v := 2*1/radius y
  let z := (ratio 1 y v)⁻¹ • y
  have hr := radius_pos hy
  have ha := ratio_pos 1 y (show 0 ≤ v by unfold v; positivity)
  have hz : radius z = (ratio 1 y v)⁻¹ * radius y :=
    Stress.Geometry.radius_smul (inv_nonneg.mpr ha.le) y
  have hp : 0 < radius z := hz.symm ▸ mul_pos (inv_pos.mpr ha) hr
  have hz' : z ≠ 0 := by intro he; simp [he,radius] at hp
  obtain ⟨h₁,h₂⟩ := far_scale one_pos hy
  change ratio 1 y v = _ at h₂
  refine ⟨v • (1:ℝ)⁻¹ • y,z,h₁.le,?_,hz',?_,?_,?_⟩
  · rw [hz,inv_mul_eq_div,div_le_iff₀ ha,h₂]
    linarith
  · rw [hz]
    exact mul_le_of_le_one_left hr.le (inv_le_one_of_one_le₀ (by rw [h₂]; exact le_add_of_nonneg_right (by positivity)))
  · rw [hz,inv_mul_eq_div,le_div_iff₀ ha,h₂]
    nlinarith only [min_le_left (radius y) 1,mul_le_mul_of_nonneg_right
      (min_le_right (radius y) 1) hr.le,hr]
  intro T hT
  have he := dilation (carry hc (-(log T/d))) one_pos d hy
    (show 0 ≤ v by unfold v; positivity)
  simp only [scaled,localKernel,one_rpow,one_pow,div_one,inv_one,one_smul] at he
  have hw : offset (roundLog d (fun _ => 1)) (-(log T/d)) = roundLog d (fun _ => T) := by
    funext p
    simp [offset,roundLog,sub_eq_add_neg]
  simp only [inv_one,one_smul,constantKernel,unitField,density]
  rw [← translate A hT hd (logSize 1 (v • y))]
  rw [constantKernel,unitField] at he
  conv_rhs at he => rw [shifted,hw]
  change _ - _ = _ * (shifted _ _ _ 0 ((ratio 1 y v)⁻¹ • y) - _)
  rw [he,vacuum,vacuum,hz]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong.Weak
end
