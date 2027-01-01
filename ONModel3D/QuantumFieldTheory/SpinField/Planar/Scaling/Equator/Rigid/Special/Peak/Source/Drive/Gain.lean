module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Drive.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Insertion.Level
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Insertion.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Surface.Direction
import Mathlib.Tactic.Ring

/-! Transfer the primary law to the true source, its logarithmic
derivative and the differentiated cutoff. All local estimates
hold along the same ultrafilter of visits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Drive

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame cut cut_one)
open Equator.Quiet.Profile (gain codim)
open Critical Critical.Interaction NonGaussian
open Selection.Speed (spacing)
open Source.Insertion (drift driveTest)
open scoped Topology

structure Scaled (u : Ultrafilter ℕ) (F : ℕ → Frame) (d : ℝ) : Prop where
  free : ∀ i, IsFreeBoundaryState betaChi (F i).ν
  gain : ∀ s : ℝ, ∀ v : ℕ → ℝ, Tendsto v u (𝓝 s) →
    Tendsto (fun i => gain (F i).ν (F i).t (exp (v i))) u (𝓝 (exp (-d*s)))
  slope : ∀ s : ℝ, ∀ v : ℕ → ℝ, Tendsto v u (𝓝 s) →
    Tendsto (fun i => (codim (F i).ν ((F i).t + v i),Source.Insertion.drift (F i).ν ((F i).t + v i))) u (𝓝 (d,0))

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {P : FieldLaw 2} {d : ℝ} {u : Ultrafilter ℕ} {F : ℕ → Frame}
    {v : ℕ → ℝ} {ω b : ℕ → Point 2 → ℝ} {L D : Point 2 → ℝ}

theorem scaled (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hP : P ∈ primaryLaws ν S p) (hs : Scales P (3-d))
    (he : ∀ i, (F i).ν = ν)
    (ht : Tendsto (Cloud.time F) atTop atTop)
    (hY : Tendsto ((law ν S (probeUnit ν S p) ∘ spacing) ∘ Cloud.time F) atTop (𝓝 P))
    (hu : (u : Filter ℕ) ≤ atTop) : Scaled u F d := by
  refine ⟨fun i => by rw [he]; exact hν,fun s v hv => ?_,fun s v hv => ?_⟩
  · have hh := Insertion.gain_along hν hS hp hP hs ht hY hu (exp_pos _) hv.rexp
    rw [sub_sub_cancel,rpow_def_of_pos (exp_pos _),log_exp,mul_comm] at hh
    simp only [he]
    exact hh
  have hh := Insertion.slope_along hν hS hp hP hs ht hY hu hv
  rw [sub_sub_cancel] at hh
  simp only [he]
  exact hh

theorem cutoff (hv : Tendsto v u atTop) : Germ u (fun i => cut (v i)) 1 := by
  have he (p : Point 2) (y : ℕ → Point 2) (hy : Tendsto y u (𝓝 p)) :
      ∀ᶠ i in u, cut (v i) (y i) = 1 := by
    filter_upwards [hv.eventually (eventually_gt_atTop 0),hv.eventually_ge_atTop (‖p‖+1),
      hy.norm.eventually_le_const (lt_add_one _)] with i hi hi' hj
    exact cut_one hi (hj.trans hi')
  refine ⟨fun p y hy => tendsto_const_nhds.congr' ((he _ _ hy).mono fun _ hi => hi.symm),?_⟩
  intro p y z hy hz
  refine ⟨0,le_rfl,?_⟩
  filter_upwards [he _ _ hy,he _ _ hz] with i hi hj
  rw [hi,hj,sub_self,abs_zero,zero_mul]

theorem Scaled.codimension (h : Scaled u F d) (hl : Germ u ω L) :
    Germ u (fun i x => codim (F i).ν ((F i).t + ω i x)) (fun _ => d) := by
  have hd (i : ℕ) (s : ℝ) : HasDerivAt (fun t => codim (F i).ν ((F i).t+t))
      (Source.Insertion.drift (F i).ν ((F i).t+s)) s := by
    simpa only [Function.comp_def,mul_one] using
      (Insertion.codim_hasDerivAt (h.free i) ((F i).t+s)).comp s
        ((hasDerivAt_id' s).const_add (F i).t)
  exact hl.comp (G := fun _ => d) (K := fun _ => 0) hd
    (fun _ _ hv => (h.slope _ _ hv).fst_nhds) (fun _ _ hv => (h.slope _ _ hv).snd_nhds)

theorem Scaled.field (h : Scaled u F d) (hv : Tendsto v u atTop) (hl : Germ u ω L) :
    Germ u (fun i => (F i).source (cut (v i)) (ω i)) (Optics.intensity d L) := by
  have hd := hl.comp (G := fun s => exp (-d*s)) (K := fun s => -d * exp (-d*s))
    (fun i => Insertion.gain_hasDerivAt_exp (h.free i) (F i).t) h.gain
    (fun _ _ hs => (h.slope _ _ hs).fst_nhds.neg.mul (h.gain _ _ hs))
  have hb := (cutoff hv).mul hd
  rw [one_mul] at hb
  exact hb

theorem Scaled.shift (h : Scaled u F d) (hv : Tendsto v u atTop) (hl : Germ u ω L)
    (hb : Germ u b D) :
    Germ u (fun i => driveTest (F i) ((F i).source (cut (v i)) (ω i)) (ω i) (b i))
      (Surface.delta d L D 0) := by
  have he : Surface.delta d L D 0 = (-(fun _ : Point 2 => d) * Optics.intensity d L) * D := by
    funext x
    simp only [Surface.delta,Surface.ratio_zero,Pi.mul_apply,Pi.neg_apply]
    ring
  rw [he]
  exact ((h.codimension hl).neg.mul (h.field hv hl)).mul hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Drive
end
