module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Surface.Continuous
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Optics.Carry
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Realize a background and each bounded logarithmic change
by the very same sites, apertures and exterior cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Surface

open Filter MeasureTheory Real Set Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame)
open Optics (intensity window Whole)
open Critical
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {C d R : ℝ}
    {u : Ultrafilter ℕ} {F : ℕ → Frame} {y : Point 2}
    {a r x l : ℕ → ℝ} {φ : ℝ → ℝ} {L D : Point 2 → ℝ}

theorem perturb (hp : Whole (intensity d L)) (hl : Continuous L)
    (hd : Continuous D) (hb : ∀ q, |D q| ≤ R) (t : ℝ) :
    Whole (intensity d (L + t • D)) := by
  obtain ⟨B,hB,hh⟩ := hp
  have hc : Continuous (intensity d (L+t • D)) :=
    (continuous_const.mul (hl.add (hd.const_smul t))).rexp
  refine ⟨B * exp (|-d*t| * R),by positivity,hh.size,by positivity,hh.fixed,
    fun i => Fin.elim0 i,hc.measurable,fun q => ?_⟩
  have he : intensity d (L+t • D) q = intensity d L q * exp ((-d*t)*D q) := by
    simp only [intensity,Pi.add_apply,Pi.smul_apply,smul_eq_mul,← exp_add]
    congr 1
    ring
  rw [he,abs_mul,abs_of_pos (exp_pos _),mul_right_comm B]
  refine mul_le_mul (hh.bound _) (exp_le_exp.mpr ?_) (exp_pos _).le
    ((abs_nonneg _).trans (hh.bound _))
  exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _))

def sample (G : Frame) (a l d : ℝ) (L : Point 2 → ℝ) (y : Point 2) (i : ℕ) :=
  G.pair l l (Lattice.siteAt G y) (window (intensity d L) i) L / a^2

variable (h : Cloud.Route u F ν a r x l C φ)
    (A : Mixed.Table u ν (Cloud.time F) (Reference.reading F a))
    (hρ : ∀ i, (F i).ρ = l i^2)

include h hρ

theorem sites (hl : Continuous L) (hy : y ≠ 0) :
    Expansion.Sites u F l l l (fun i => Lattice.siteAt (F i) y) (fun _ => L) y L := by
  have hz : Tendsto (fun i => (F i).position (Lattice.siteAt (F i) y)) u (𝓝 y) :=
    Lattice.position_limit (F := F) h.setup.top tendsto_const_nhds
  exact ⟨Eventually.of_forall hρ,Eventually.of_forall fun _ => le_rfl,
    Eventually.of_forall fun _ => le_rfl,h.hole,h.hole,hz,hy,tendsto_const_nhds,
    (hl.tendsto y).comp hz⟩

theorem sample_limit (hp : Whole (intensity d L)) (hl : ContDiff ℝ 1 L) (hy : y ≠ 0) :
    Tendsto (fun i => sample (F i) (a i) (l i) d L y i)
      u (𝓝 (Optics.result A φ d L 0 y)) := by
  have hs := sites h hρ hl.continuous hy
  obtain ⟨B,hB⟩ := hp.applied (fun _ => (exp_pos _).le)
  have hi : ContDiff ℝ 1 (intensity d L) := (contDiff_const.mul hl).exp
  exact Tangent.convergence h A hs ⟨Eventually.of_forall hB,
    Optics.window_tracks h.setup.large hi.continuous,Optics.window_varies h.setup.large hi
      (x := 0) tendsto_const_nhds,Optics.window_varies h.setup.large hi hs.center⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Surface
end
