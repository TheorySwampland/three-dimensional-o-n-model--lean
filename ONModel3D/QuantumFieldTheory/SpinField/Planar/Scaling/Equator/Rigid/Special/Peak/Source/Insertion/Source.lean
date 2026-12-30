module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Insertion.Curve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Insertion.Differential
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Cut
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Ring

/-! Differentiate the true source and its removal from either
hole, holding both lattice sites fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Insertion

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame)
open scoped Topology

open Critical NonGaussian
open Equator.Quiet.Profile (gain codim smooth smooth_contDiff bump bump_smooth bump_compact)
open Equator.Quiet.Profile.Insertion (cut cut_smooth)

def drive (F : Frame) (f ω : Point 2 → ℝ) (x : Point 2) :=
  -codim F.ν (F.t + ω x) * f x

def driveTest (F : Frame) (f ω b : Point 2 → ℝ) := drive F f ω * b

theorem continuous_codim {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) : Continuous (codim ν) :=
  continuous_iff_continuousAt.mpr fun t => (codim_hasDerivAt hν t).continuousAt

theorem continuous_drift {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) : Continuous (drift ν) := by
  have hc := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp bump_smooth).2).2
  exact (smooth_contDiff hν hc bump_compact.deriv.deriv).continuous.div_const 2

variable {F : Frame} {W ω b : Point 2 → ℝ}

theorem source_at (hν : IsFreeBoundaryState betaChi F.ν)
    (W ω b : Point 2 → ℝ) (t : ℝ) (x : Point 2) :
    HasDerivAt (fun r : ℝ => F.source W (ω + r • b) x)
      (driveTest F (F.source W (ω + t • b)) (ω + t • b) b x) t := by
  have h := gain_hasDerivAt_exp hν F.t (ω x + t * b x)
  have hd := (h.comp t (((hasDerivAt_id' t).mul_const (b x)).const_add (ω x))).const_mul (W x)
  refine hd.congr_deriv ?_
  simp only [driveTest, drive, Frame.source, Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem source_curve (hν : IsFreeBoundaryState betaChi F.ν)
    (hW : Continuous W) (hK : HasCompactSupport W) (ho : Continuous ω) (hb : Continuous b) :
    Curve (fun r : ℝ => F.source W (ω + r • b))
      (fun r => driveTest F (F.source W (ω + r • b)) (ω + r • b) b) := by
  have he : Continuous (fun p : ℝ × Point 2 => (ω + p.1 • b) p.2) :=
    (ho.comp continuous_snd).add (continuous_fst.mul (hb.comp continuous_snd))
  have hg : Continuous (fun r => gain F.ν F.t (exp r)) :=
    continuous_iff_continuousAt.mpr fun t => (gain_hasDerivAt_exp hν F.t t).continuousAt
  have hf : Continuous (fun p : ℝ × Point 2 => F.source W (ω + p.1 • b) p.2) :=
    (hW.comp continuous_snd).mul (hg.comp he)
  have hc : Continuous (fun p : ℝ × Point 2 => codim F.ν (F.t + (ω + p.1 • b) p.2)) :=
    (continuous_codim hν).comp (continuous_const.add he)
  refine ⟨hf, (hc.neg.mul hf).mul (hb.comp continuous_snd), source_at hν W ω b,
    tsupport W, hK, ?_⟩
  intro t x hx
  have hw := image_eq_zero_of_notMem_tsupport hx
  simp [Frame.source, hw, driveTest, drive]

theorem removed_curve (F : Frame) {f g : ℝ → Point 2 → ℝ} (h : Curve f g) (u : ℝ) (z : Site) :
    Curve (fun t => F.removed u z (f t)) (fun t => F.removed u z (g t)) :=
  h.mask ((cut_smooth u).continuous.comp
    (show Continuous (fun x => x - F.position z) from continuous_id.sub continuous_const))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Insertion
end
