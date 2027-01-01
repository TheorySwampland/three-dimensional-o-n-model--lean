module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Central.Dose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Central.Line
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Signed interpolation stays inside the same local Hölder class. An absolute
majorant for the direction controls both sides of the affine segment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Central

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame PositiveSource)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Strong (Placement)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {s : Scene hν hS hp} {z : Peak.Sample} {r : Rates} {m : ℕ}
    {F : Frame} {w : Window} {B C R A b σ v K M : ℝ} {f : Point 2 → ℝ}

open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Rate Pricing Edge cut cut_zero cut_mem cut_one)
open Equator.Quiet.Profile.Price (Paid)
open Equator.Quiet.Profile.Transport
open QFTInfra.LatticeMaximalCorrelation (shift shift_zero)
open Source.Representation
open Source.Expansion (Schedule affine Series actual corrected)
open Source.Insertion (cov)
open Source.Lattice (siteAt)

variable {q t l a d u H L E J N : ℝ} {x : Point 2} {g ω : Point 2 → ℝ}
    {Y Z : Observable} {j : Site}

variable {G : Rig F.ν}
open Equator.Quiet.Profile.Insertion
open Source.Expansion (counter_le counter_nonneg)
open Source.Cloud (cov_smul cov_sub)

open Source.Expansion (Leg Posted measured Segment)
variable {h₀ : ℝ}

open Source.Motion (D Q D_pos Q_nonneg quadratic_norm)
open Equator.Quiet.Profile.Insertion (cut_smooth cut_compact)
variable {W y : ℝ} {p₀ : Point 2}

namespace Dose

variable (h : Dose F G K W v σ)
include h

theorem regular (t : ℝ) (ht : |t| ≤ 1) : Local G (affine (cut W) (direction F K W v σ) t) := by
  have hf := profile_local G h.width (show (0:ℝ) ∈ Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩)
    (show (0:ℝ) ∈ Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩)
  rw [flat] at hf
  have hu := h.pos
  refine ⟨⟨Source.Expansion.compact hf.source.toCompactSource h.compact t,
    fun y => ?_⟩,fun y hy => ?_⟩
  · have hi : |t * direction F K W v σ y| ≤ cut W y := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans (h.bound y)
    simp only [affine,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mem_Icc]
    constructor <;> linarith only [(abs_le.mp hi).1,(abs_le.mp hi).2,(cut_mem W y).2,G.large]
  have hp := zero_lt_one.trans_le h.width
  have hi : |direction F K W v σ y - direction F K W v σ 0| ≤ G.V.H * ‖y‖^G.V.σ := by
    have h₁ := boost_bound G h.time h.small.1.le y
    have h₂ := zero_le_one.trans G.positive
    have h₃ := G.V.field
    have ht : ‖y‖^2 ≤ ‖y‖^G.V.σ := by
      by_cases hz : y = 0
      · simp [hz,Real.zero_rpow G.V.exponent.1.ne']
      rw [← rpow_natCast]
      exact rpow_le_rpow_of_exponent_ge (norm_pos_iff.mpr hz) hy
        (by push_cast; linarith only [G.V.exponent.2,G.V.T.E.test.small])
    simp only [direction,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,
      profile_at h.width hy,profile_at h.width (by simp : ‖(0:Point 2)‖ ≤ 1),
      cut_one hp (hy.trans h.width),cut_one hp (by simpa using hp.le : ‖(0:Point 2)‖ ≤ W),
      ← mul_sub,sub_sub_sub_cancel_right,abs_mul,abs_of_pos (inv_pos.mpr hu)]
    rw [inv_mul_le_iff₀ hu,G.holder]
    exact h₁.trans ((mul_le_mul_of_nonneg_left (mul_le_mul h.lower ht
      (sq_nonneg _) hu.le) (mul_nonneg h₂ h₃)).trans (by
        linarith only [show 0 ≤ G.slope*G.B*dose K σ W*‖y‖^G.V.σ by positivity]))
  simp only [affine,Pi.add_apply,Pi.smul_apply,smul_eq_mul,cut_one hp (hy.trans h.width),
    cut_one hp (by simpa using hp.le : ‖(0:Point 2)‖ ≤ W),add_sub_add_left_eq_sub,
    ← mul_sub,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans hi

theorem line (hρ : F.ρ ∈ Ioc (0:ℝ) 1) (ht : 0 ≤ F.t) :
    Line F G (cut W) (direction F K W v σ) := by
  let g := direction F K W v σ
  have hf : Local G (cut W) := by
    simpa only [affine,zero_smul,add_zero] using h.regular 0 (by norm_num)
  let u := fun y => |g y|
  have hc : CompactSource u := ⟨h.compact.integrable.abs,h.compact.compact.abs⟩
  have hj := (G.graph.estimate rfl ht hρ (4*W) (by linarith only [h.width])
    _ u hf.source hc (fun y => abs_nonneg _) (fun y hy => by
      simp only [u,g,h.support y hy.le,abs_zero])
    (fun y => (h.control y).trans (cut_mem _ _).2)).1
  refine ⟨hf,h.regular,⟨G.V.P.free,hρ.1,hf.source.toCompactSource,h.compact,
    fun s hs => (h.regular s hs).source,fun s hs => ?_⟩⟩
  have hs' := (h.regular s hs).source
  refine (Frame.mass_mono G.V.P.free hρ.1 hs'.toCompactSource
    (Source.Expansion.compact hf.source.toCompactSource hc 1) hs'.nonneg ?_).trans hj
  intro y
  simp only [u,g,affine,Pi.add_apply,Pi.smul_apply,smul_eq_mul,one_mul]
  refine add_le_add le_rfl ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) hs

end Dose

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Central
end
