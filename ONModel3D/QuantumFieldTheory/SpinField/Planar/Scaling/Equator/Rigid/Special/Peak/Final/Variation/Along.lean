module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Insertion.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Ward.Velocity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Parameter derivatives with joint continuity in the spatial and scalar variables.
The optical multiplier can be nonzero everywhere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation

open Filter Real Set Stress.Fixed NonGaussian
open Equator.Quiet.Profile (gain codim)
open Equator.Quiet.Profile.Insertion (Frame)
open Equator.Quiet.Profile.Transport
open Source.Expansion (affine)
open Source.Insertion (Curve Tangent driveTest drive drift)
open QFTInfra.Foundation (Point)
open scoped Topology

variable {F : Frame} {a : Velocity} {ω b W f g : Point 2 → ℝ}
    {u v p q : ℝ → Point 2 → ℝ}

structure Along (u v : ℝ → Point 2 → ℝ) : Prop where
  value : Continuous (Function.uncurry u)
  slope : Continuous (Function.uncurry v)
  has : ∀ t x, HasDerivAt (fun r => u r x) (v t x) t

namespace Along

theorem of_curve (h : Curve u v) : Along u v := ⟨h.value,h.slope,h.has⟩

theorem add (h : Along u v) (k : Along p q) :
    Along (fun t => u t + p t) (fun t => v t + q t) :=
  ⟨h.value.add k.value,h.slope.add k.slope,fun t x => (h.has t x).add (k.has t x)⟩

theorem sub (h : Along u v) (k : Along p q) :
    Along (fun t => u t - p t) (fun t => v t - q t) :=
  ⟨h.value.sub k.value,h.slope.sub k.slope,fun t x => (h.has t x).sub (k.has t x)⟩

theorem mul (h : Along u v) (k : Along p q) :
    Along (fun t => u t * p t) (fun t => v t * p t + u t * q t) :=
  ⟨h.value.mul k.value,(h.slope.mul k.value).add (h.value.mul k.slope),
    fun t x => (h.has t x).mul (k.has t x)⟩

theorem const_mul (h : Along u v) (hf : Continuous f) :
    Along (fun t => f*u t) (fun t => f*v t) :=
  ⟨(hf.comp continuous_snd).mul h.value,(hf.comp continuous_snd).mul h.slope,
    fun t x => (h.has t x).const_mul _⟩

theorem line (hf : Continuous f) (hg : Continuous g) : Along (affine f g) (fun _ => g) := by
  refine ⟨(hf.comp continuous_snd).add (continuous_fst.mul (hg.comp continuous_snd)),
    hg.comp continuous_snd,fun t x => ?_⟩
  simpa only [one_mul] using! (((hasDerivAt_id' t).mul_const (g x)).const_add (f x))

def kappa (F : Frame) (ω b : Point 2 → ℝ) (t : ℝ) (x : Point 2) :=
  codim F.ν (F.t + affine ω b t x)

def change (F : Frame) (ω b : Point 2 → ℝ) (t : ℝ) (x : Point 2) :=
  Source.Insertion.drift F.ν (F.t + affine ω b t x) * b x

theorem optical (hν : IsFreeBoundaryState betaChi F.ν) (ho : Continuous ω) (hb : Continuous b) :
    Along (kappa F ω b) (change F ω b) := by
  have he := (continuous_const (y := F.t)).add (line ho hb).value
  refine ⟨(Source.Insertion.continuous_codim hν).comp he,
    ((Source.Insertion.continuous_drift hν).comp he).mul (hb.comp continuous_snd),fun t x => ?_⟩
  exact (Source.Insertion.codim_hasDerivAt hν _).comp t
    (((line ho hb).has t x).const_add F.t)

def factor (F : Frame) (ω b : Point 2 → ℝ) (t : ℝ) (x : Point 2) :=
  gain F.ν F.t (exp (affine ω b t x))

theorem amplitude (hν : IsFreeBoundaryState betaChi F.ν) (ho : Continuous ω) (hb : Continuous b) :
    Along (factor F ω b) (fun t => driveTest F (factor F ω b t) (affine ω b t) b) := by
  have he : Continuous (fun r => gain F.ν F.t (exp r)) :=
    continuous_iff_continuousAt.mpr fun t => (Source.Insertion.gain_hasDerivAt_exp hν F.t t).continuousAt
  have hv := he.comp (line ho hb).value
  refine ⟨hv,((optical hν ho hb).value.neg.mul hv).mul (hb.comp continuous_snd),fun t x => ?_⟩
  exact (Source.Insertion.gain_hasDerivAt_exp hν F.t _).comp t ((line ho hb).has t x)

end Along

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation
end
