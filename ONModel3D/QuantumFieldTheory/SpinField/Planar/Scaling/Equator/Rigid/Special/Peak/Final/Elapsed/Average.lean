module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Elapsed.Window
import Mathlib.Tactic.Positivity

/-! Write the moving endpoint interval as a fixed
probability integral before varying the curvature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Source.Motion Source.Insertion
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Elapsed

variable {F : Frame} {w : Window} {u t s : ℝ} {W ω b : Point 2 → ℝ}
variable {n m : ℝ} {K : Set (Point 2)}
    {A : Type*} [TopologicalSpace A] [CompactSpace A] [FirstCountableTopology A]

open Seam (P k B)

variable (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hA : IsBoundedObservable F.A) (hw : 0 < w.f)

def inner (F : Frame) (w : Window) (t s : ℝ) (x : Point 2) :=
  ∫ v in t..shiftTime t s x, k F w v s x

theorem average (F : Frame) (w : Window) (t s : ℝ) (x : Point 2) :
    inner F w t s x =
    log (D s x) * ∫ r in Icc (0:ℝ) 1, k F w (log (D s x)*r+t) s x := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
    ← smul_eq_mul,intervalIntegral.smul_integral_comp_mul_add
      (fun v => k F w v s x),mul_zero,mul_one,zero_add,add_comm _ t]
  rfl

include hν hρ hA hw

theorem continuous_inner {t s : A → ℝ} {x : A → Point 2}
    (ht : Continuous t) (hs : Continuous s) (hx : Continuous x) (hp : ∀ a, 0 ≤ s a) :
    Continuous (fun a => inner F w (t a) (s a) (x a)) := by
  have hd := continuous_duration hs hx hp
  simp_rw [average]
  refine hd.mul (Continuity.integrate (μ := volume)
    (f := fun a r => k F w (log (D (s a) (x a))*r+t a) (s a) (x a)) isCompact_Icc ?_)
  exact Scalar.continuous_k hν hρ hA hw
    (((hd.comp continuous_fst).mul (continuous_subtypeVal.comp continuous_snd)).add
      (ht.comp continuous_fst)) (hs.comp continuous_fst)
    (hx.comp continuous_fst) (fun p => hp p.1)

theorem continuous_B (n : ℝ) {t s : A → ℝ}
    (ht : Continuous t) (hs : Continuous s) (hm : 0 < m) (hp : ∀ a, m ≤ s a) :
    Continuous (fun a => B F w n (t a) (s a)) := by
  refine integrate n hs hm hp (f := fun a x => inner F w (t a) (s a) x) ?_
  intro K hk
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hk
  exact continuous_inner hν hρ hA hw (ht.comp continuous_fst) (hs.comp continuous_fst)
    (continuous_subtypeVal.comp continuous_snd) (fun p => hm.le.trans (hp p.1))

theorem continuous_time (hs : 0 ≤ s) (x : Point 2) :
    Continuous (fun t => k F w t s x) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  let S := Icc (t-1) (t+1)
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp isCompact_Icc
  have h : ContinuousOn (fun t => k F w t s x) S :=
    continuousOn_iff_continuous_domRestrict.mpr (Scalar.continuous_k hν hρ hA hw
      continuous_subtypeVal continuous_const continuous_const (fun _ => hs))
  exact h.continuousAt (Icc_mem_nhds (sub_lt_self _ one_pos) (lt_add_one _))

end Elapsed

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
