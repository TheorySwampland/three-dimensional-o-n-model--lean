module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Contact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The central chart changes the logarithmic length by at most the squared aperture divided by the squared magnetic radius. Affinity transfers this gain through the contact estimate. -/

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
open QFTInfra.Foundation (radius)
open Stress.Geometry (radius_pos)
open Motion (LengthPair)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : Ultrafilter ℕ}
    {F : ℕ → Frame} {a r x l : ℕ → ℝ} {φ : ℝ → ℝ} {H C : ℝ}

    {f g ω : Point 2 → ℝ} {y : Point 2} {M s d b σ R K J : ℝ}
    {N m : ℕ} {z : ℕ → Site}
variable {D V U v t B L ε : ℝ} {j : Site} {n : ℕ} {c : Control} {S : Frame.Shell ν ceiling c}

variable {A : Mixed.Table u ν (time F) (Reference.reading F a)} {η : ℝ}

theorem Check.zero (t : Check f ω H y) : Check f 0 H y := ⟨t.left.zero,t.right.zero⟩

theorem Contact.diff (aa : Contact (F := F) (a := a) A φ U H η B)
    (h : Check f 0 H y) (k : Check g 0 H y) (hy : y ≠ 0) :
    |compactPair A φ f 0 0 y - compactPair A φ g 0 0 y| ≤
      2*B*shape η (radius y) := by
  have hh : ∀ p : Point 2, ‖p‖ ≤ 1 → |(0 : Point 2 → ℝ) p| ≤ H :=
    fun _ _ => by rw [Pi.zero_apply,abs_zero]; linarith only [h.left.size]
  refine (abs_sub_le _ (vacuum U y) _).trans ?_
  rw [abs_sub_comm (vacuum U y)]
  exact (add_le_add (aa h hy hh) (aa k hy hh)).trans_eq (by ring)

theorem log_zero (L : ℝ) (p : Point 2) :
    logSize L 0 p = Motion.base (L⁻¹ • p) := by
  have h₀ : quadratic 0 = 0 := by simp [quadratic,radius]
  rw [log_eq,window,h₀,add_zero,one_smul,sub_zero]
  simp [Motion.base,h₀]

theorem small_log (hL : 1 ≤ L) (hy : radius y ≤ R) :
    |logSize L 0 y| ≤ R^2/L^2 := by
  have h₀ := zero_lt_one.trans_le hL
  rw [log_zero,abs_of_nonneg (log_bounds _).1]
  refine (log_bounds _).2.trans ?_
  have hr : 0 ≤ radius y := (norm_nonneg _).trans (Collision.norm_le_radius y)
  rw [quadratic,Stress.Geometry.radius_smul (by positivity : 0 ≤ L⁻¹)]
  field_simp
  nlinarith only [pow_le_pow_left₀ hr hy 2,sq_nonneg R]

theorem optical (h : Route u F ν a r x l C φ)
    (a' : Contact (F := F) (a := a) A φ U H η B)
    (t : Check f (logSize L 0) H y)
    (hL : 1 ≤ L) (hy : y ≠ 0) (hr : radius y ≤ R) :
    |compactPair A φ f (logSize L 0) 0 y - compactPair A φ f 0 0 y| ≤
      R^2/L^2 * (2*B*shape η (radius y)) := by
  let g := fun p : Point 2 => min 1 (‖p‖/‖y‖)
  have hg : Continuous g := by unfold g; fun_prop
  have hy' := norm_pos_iff.mpr hy
  have h₀ : g 0 = 0 := by simp [g]
  have h₁ : g y = 1 := by simp [g,div_self hy'.ne']
  have hu : ∀ p : Point 2, ‖p‖ ≤ 1 → |g p| ≤ H := fun p _ => by
    rw [abs_of_nonneg (show 0 ≤ g p by unfold g; positivity)]
    exact (min_le_left ..).trans (by linarith only [t.left.size])
  have t' : Check f g H y := ⟨t.left.relength hg (by rw [h₀,abs_zero]; linarith only [t.left.size]),
    t.right.relength hg (by rw [h₁,abs_one]; linarith only [t.left.size])⟩
  have hx : logSize L 0 0 = 0 := by simp [log_zero,Motion.base,quadratic,radius]
  rw [length h A t.left hy hx hg h₀ h₁,abs_mul]
  refine mul_le_mul (small_log hL hr) ?_ (abs_nonneg _) (by positivity)
  refine (abs_sub_le _ (vacuum U y) _).trans ?_
  rw [abs_sub_comm (vacuum U y)]
  have hh : ∀ p : Point 2, ‖p‖ ≤ 1 → |(0 : Point 2 → ℝ) p| ≤ H :=
    fun _ _ => by rw [Pi.zero_apply,abs_zero]; linarith only [t.left.size]
  exact (add_le_add (a' t' hy hu) (a' t.zero hy hh)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong
end
