module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Reference.Signed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! On each bounded interval of logarithmic shifts, use a fixed
small hole for derivatives. The error for this hole only needs
to be bounded in units of the sampled amplitude. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Reference

open Filter MeasureTheory Real Set
open Equator.Quiet.Profile.Insertion (Frame)
open Equator.Quiet.Profile (bump smooth codim Primitive)
open Source.Insertion (drift)
open scoped Topology

def Ward (u : Ultrafilter ℕ) (F : ℕ → Frame) (L a : ℕ → ℝ) : Prop :=
  ∀ j, Test j → ∀ B > (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ i in u,
    ∀ s, |s| ≤ B → |signed (F i) j (L i) h s +
      smooth (F i).ν (deriv j) ((F i).t+s) / 2| ≤ ε * a i

def TraceBound (u : Ultrafilter ℕ) (F : ℕ → Frame) (L a : ℕ → ℝ) : Prop :=
  ∀ B : ℝ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ D > (0:ℝ), ∀ᶠ i in u,
    ∀ s, |s| ≤ B → |traceAt (F i) (L i) h s| ≤ D * a i

variable {u : Ultrafilter ℕ} {F : ℕ → Frame} {L a : ℕ → ℝ} {B : ℝ}

open Critical NonGaussian Stress.Fixed
open Cloud (time)

theorem traceBound {ν : ProbabilityMeasure (SpinConfiguration 2)} {M r : ℕ → ℝ} {c P : ℝ}
    (A : Mixed.Table u ν (time F) (reading F a))
    (hF : ∀ i, (F i).ν = ν) (ht : Tendsto (time F) u atTop)
    (hν : IsFreeBoundaryState betaChi ν) (hu : (u : Filter ℕ) ≤ atTop)
    (hP : 0 ≤ P) (hL : Tendsto L u atTop)
    (he : ∀ᶠ i in u, L i ≤ exp (c * M i) ∧ 0 < a i ∧ r i ∈ Icc (0:ℝ) (1/2) ∧
      Primitive (F i).ν (F i).V (exp (F i).t) (M i) c P (r i) (a i) (F i).A) :
    TraceBound u F L a := by
  intro B
  filter_upwards [Ioo_mem_nhdsGT (show 0 < exp (-B-1)/4 by positivity)] with h hh
  exact trace_bound A hF ht hν hu hh.1 (by linarith only [hh.2]) hP hL he

variable (hw : Ward u F L a) (hb : TraceBound u F L a) (ha : ∀ᶠ i in u, 0 < a i)

include hw hb ha

theorem derivative_bound (hB : 0 < B) {j : ℝ → ℝ} (hj : Test j) :
    ∃ C > (0:ℝ), ∀ᶠ i in u, ∀ s, |s| ≤ B →
      |smooth (F i).ν (deriv (deriv j)) ((F i).t+s) / 2| ≤ C * a i := by
  obtain ⟨_, ⟨D,hD,hd⟩, he⟩ :=
    ((hb (B+1)).and (hw _ hj.derivative B hB 1 one_pos)).exists
  have hm := mass_nonneg (deriv j)
  refine ⟨1 + mass (deriv j) * D, by positivity, ?_⟩
  filter_upwards [ha, hd, he] with i hai hdi hei s hs
  have hp := hj.derivative.bound hj.zero hs hai hD hdi
  have hh := hei s hs
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp hp).1, (abs_le.mp hp).2,
    (abs_le.mp hh).1, (abs_le.mp hh).2]

def curvature (F : Frame) (s : ℝ) :=
  smooth F.ν (deriv (deriv (deriv bump))) (F.t+s) / 2

theorem drift_bound (hB : 0 < B) :
    ∃ C > (0:ℝ), ∀ᶠ i in u, ∀ s, |s| ≤ B →
      |Source.Insertion.drift (F i).ν ((F i).t+s)| ≤ C * a i ∧ |curvature (F i) s| ≤ C * a i := by
  obtain ⟨C,hC,hc⟩ := derivative_bound hw hb ha hB test_bump
  obtain ⟨D,_,hd⟩ := derivative_bound hw hb ha hB test_bump.derivative
  refine ⟨max C D, hC.trans_le (le_max_left ..), ?_⟩
  filter_upwards [ha,hc,hd] with i hai hci hdi s hs
  exact ⟨(hci s hs).trans (mul_le_mul_of_nonneg_right (le_max_left ..) hai.le),
    (hdi s hs).trans (mul_le_mul_of_nonneg_right (le_max_right ..) hai.le)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Reference
end
