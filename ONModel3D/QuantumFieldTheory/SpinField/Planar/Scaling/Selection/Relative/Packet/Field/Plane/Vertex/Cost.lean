module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Setup
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A single polynomial layer price controls the sixth-power
pairing at every distance. For the box radius this price is
summable on every regular letter observable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex

open Critical MeasureTheory Filter Stress
open Equator.Rigid (normalizedLaw normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open QFTInfra.Foundation (Point Config)
open Stress.Shear.Net.Window (Atom placed reflected radial)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} (s : Radial.System Q Δ)

open QFTInfra.Foundation (radius)
open Stress.Insertion.Radial (Lowest Eigen)
open Annulus.Symmetry (fixedEigen mem_eigen)
open Reference Meet.Reading
open LocalTest (regular)
open Low (Observation Setup)
open Meet.Restart.Layer (slice_summable slice_hasSum)
local notation "G" => magneticExtension (normalizedKernel Q)
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {m : ℕ} {v : Model Q Δ m A} (h : Joint Q) {z : space Q Δ}

theorem cost (hz : Eigen G Δ 3 z) (hl : Lowest z)
    {r : Spacing} {F : Radial.Ambient Q} (hF : F ∈ Radial.interior Q 0 r)
    (x : Point 2) :
    |radius x ^ 6 * ⟪insertion s h z x unit,F⟫| ≤
      (2*r.val+2)^6 * ‖z‖ * ‖F‖ := by
  have hr : 0 < r.val := r.property
  have hx : 0 ≤ radius x := Real.sqrt_nonneg _
  rcases le_or_gt (radius x) (2*r.val+2) with hd|hd
  · rw [abs_mul,abs_of_nonneg (pow_nonneg hx _),mul_assoc]
    have ht := abs_real_inner_le_norm (insertion s h z x unit) F
    rw [insertion_norm,show unit.val = 1 from rfl,one_pow,inv_one,one_mul] at ht
    exact mul_le_mul (pow_le_pow_left₀ hx hd _) ht (abs_nonneg _) (by positivity)
  refine (uniform s h hz hl hd hF).trans ?_
  have hs : (2*r.val)^3 ≤ (2*r.val+2)^6 := by
    refine (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_two) 3).trans ?_
    exact pow_le_pow_right₀ (by linarith only [hr]) (by decide : 3 ≤ 6)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs (norm_nonneg _)) (norm_nonneg _)

theorem exact_lift (v : Model Q Δ m A) {n : ℕ} {F : regular v.fixed}
    {f : (↥(box n) → A) → ℝ} (hF : F.val = (Hilbert.tests v.q).expand (box n) f) :
    lift v F.val = ((v.cylinder f).vector v.system).val := by
  rw [hF]
  exact Lp.ext ((lift_expand v n f).trans ((v.cylinder f).represents v.system).symm)

theorem supported (v : Model Q Δ m A) {n : ℕ} {F : regular v.fixed} (hF : Localized n F) :
    lift v F.val ∈ Radial.interior Q 0 (Model.ball n) := by
  obtain ⟨f,hf⟩ := v.representative F hF
  rw [exact_lift v hf]
  exact ((v.cylinder f).vector v.system).property

theorem local_cost (v : Model Q Δ m A)
    (hz : Eigen G Δ 3 z) (hl : Lowest z)
    {F : regular v.fixed} {n : ℕ} (hF : Localized n F) (x : Point 2) :
    |radius x^6 * ⟪insertion v.system h z x unit,lift v F.val⟫| ≤
      ((6:ℝ)^6 * ‖z‖) * (Orbit.weight 6 n * ‖F.val‖) := by
  have hb : 2 * (Model.ball n).val + 2 ≤ 6 * ((n:ℝ)+1) := by
    change 2*(2*((n:ℝ)+1))+2 ≤ _
    linarith only [Nat.cast_nonneg (α := ℝ) n]
  have hh : 0 < (Model.ball n).val := (Model.ball n).property
  refine (cost v.system h hz hl (supported v hF) x).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb 6)
    (norm_nonneg z)) (lift_norm v F.val) (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_pow,Orbit.weight]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex
end
