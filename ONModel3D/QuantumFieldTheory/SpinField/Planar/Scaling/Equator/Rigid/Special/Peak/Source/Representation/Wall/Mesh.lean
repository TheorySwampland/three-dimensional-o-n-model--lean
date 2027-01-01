module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Wall.Holder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lattice.Cell
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The compact support radius is independent of the source. The lower cutoff is fixed only after choosing a test direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Wall

open MeasureTheory Real Set Stress.Fixed NonGaussian
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift shift_zero)
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion
open Equator.Quiet.Profile.Price (Paid)
open Equator.Window.Ramp.Budget.Plan.Scale (leg)
open Selection.Observation.Estimate.Single (spin)

open Equator.Quiet.Profile.Transport
open Expansion (Schedule)
open Source.Lattice (siteAt)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {B : ℝ}

def span (T : Rate ν) := width / (2*T.margin)

theorem span_pos (T : Rate ν) : 0 < span T :=
  div_pos width_pos (by linarith only [T.margin_ge])

theorem span_small (T : Rate ν) : span T ≤ 1 :=
  (div_le_one (by linarith only [T.margin_ge] : 0 < 2*T.margin)).mpr
    (by linarith only [T.margin_ge,width_small])

structure Mesh (F : Frame) {B : ℝ} (S : Schedule F.ν B) (n m : ℕ) (l c : ℝ) : Prop where
  base : F.Ready S.P l
  size : F.ρ ≤ c/2
  price : m ≤ Gradient.radius F
  sensor : 2*S.P.U*F.ρ ≤ l
  cut : l ≤ μ S.T*(c/2)
  fine : 128 ≤ μ S.T*(c/2)*exp F.t
  threshold : n ≤ ⌈8*(δ*(c/2))*exp F.t⌉₊
  cubic : F.ρ ≤ (μ S.T*(c/2))^3

variable {F : Frame} {S : Schedule F.ν B} {n m : ℕ} {l c : ℝ} {p : Point 2}

theorem Mesh.offset (h : Mesh F S n m l c) (p : Point 2) :
    ‖p - F.position (siteAt F p)‖ ≤ F.ρ := by
  rw [← dist_eq_norm,dist_comm]
  exact (F.position_dist p).trans (by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    exact h.base.large)

theorem Mesh.locate (h : Mesh F S n m l c) (hp : ‖p‖ ∈ Icc c (span S.T)) :
    let r := ‖F.position (siteAt F p)‖
    Room F S n l r ∧ ‖p‖ ≤ 2*r := by
  intro r
  have he := h.offset p
  have ha : |‖p‖-r| ≤ F.ρ := (abs_norm_sub_norm_le ..).trans he
  have hc : 0 < c := by linarith only [h.base.smooth,h.size]
  have hl : c/2 ≤ r := by linarith only [(abs_le.mp ha).2,hp.1,h.size]
  have hu : r ≤ 2*span S.T := by linarith only [(abs_le.mp ha).1,hp.1,hp.2,h.size,hc]
  have hm := mul_le_mul_of_nonneg_left hl (μ_mem S.T).1.le
  have ht : 0 < S.T.margin := by linarith only [S.T.margin_ge]
  have hs : 2*span S.T * S.T.margin = width := by
    rw [mul_comm 2,mul_assoc,span,div_mul_cancel₀ _ (by positivity)]
  refine ⟨⟨(half_pos hc).trans_le hl,?_,h.cut.trans hm,
    h.fine.trans (mul_le_mul_of_nonneg_right hm (exp_pos _).le),
    h.threshold.trans (Nat.ceil_mono ?_),h.cubic.trans (pow_le_pow_left₀ ?_ hm 3)⟩,?_⟩
  · rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right hu ht.le).trans_eq hs
  · have := δ_mem.1
    gcongr
  · exact mul_nonneg (μ_mem _).1.le (half_pos hc).le
  linarith only [(abs_le.mp ha).2,h.size,hl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Wall
end
