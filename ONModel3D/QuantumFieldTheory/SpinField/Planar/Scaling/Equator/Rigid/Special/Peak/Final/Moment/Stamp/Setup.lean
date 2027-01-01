module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Stamp.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Direction.Affine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trimmed.Gate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The original physical packet admits a short perturbation in any
decaying direction. All aperture costs use the same radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Stamp

open Real Set Metric Critical NonGaussian Stress.Fixed MeasureTheory Filter
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame cut cut_zero cut_smooth cut_compact CompactSource PositiveSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point radius)
open Source.Lattice (Window)
open Source.Insertion (drive driveTest)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {G : Primitive.Control}
    {F : Frame} {w : Window} {A B C D K R L m a q p l M H ρ : ℝ}
    {Y : Shell F.ν A G} {ω f g : Point 2 → ℝ} {c x y z : Point 2}

open Moment.Chart (plain amplitude tail amplitude_pos amplitude_le tail_mem)
open Moment.Trial (SourceData Length Budget)
open Source.Expansion (affine)

open Source.Tail (Mixture Patch)
open Offset (widen)
variable {J : Site → ℝ} {v : ℝ} {i : Fin 3}

structure Base (F : Frame) (Y : Shell F.ν A G) (w : Window)
    (M a q p C l K R : ℝ) : Prop where
  packet : Packet F Y w M a q p C l
  constants : Optics.Constants F.ν K
  bound : IsBoundedObservable F.A
  price : plain K+1 ≤ A
  size : 13568 ≤ A
  radius : 1+4*w.L ≤ R
  opening : R⁻¹ ≤ w.a
  control : Budget Y C (Chart.price K) R
  smooth : F.ρ ≤ 1/4
  time : 4 ≤ exp F.t
  mesh : (Y.P.n:ℝ) ≤ exp F.t
  mass : Y.P.C^2 ≤ R
  amount : Chart.cost K*plain K ≤ R

namespace Base

variable (h : Base F Y w M a q p C l K R)
include h

theorem large : 1 ≤ R := by linarith only [h.control.base]

theorem smooth_pos : 0 < F.ρ := by
  rw [h.packet.smooth]
  exact sq_pos_of_pos ((exp_pos _).trans_le h.packet.range)

theorem small_window {ℓ : ℝ} (hℓ : 1 ≤ ℓ) (hl : ℓ ≤ w.L) :
    Base F Y (shrink w ℓ) M a q p C l K R := by
  refine ⟨h.packet.shrink hℓ hl,h.constants,h.bound,h.price,h.size,?_,h.opening,h.control,
    h.smooth,h.time,h.mesh,h.mass,h.amount⟩
  change 1+4*ℓ ≤ R
  linarith only [hl,h.radius]

theorem patch (hf : PositiveSource f A) (hg : Positive g) :
    Patch F Y.P f g (F.mass f) := by
  have ht : exp (-F.t) ≤ 1/4 := by rw [exp_neg,one_div]; exact inv_anti₀ (by norm_num) h.time
  have hm := Mixture.budget h.smooth ht hg.source.compact 0 h.size
    (fun y => by simpa only [sub_zero,depth] using hg.spread y)
  refine hm.patch h.smooth_pos hf ⟨hg.source.toCompactSource,fun y =>
    ⟨hg.source.nonneg _,(hg.source.range _).2.trans ?_⟩⟩ le_rfl ?_ ?_
  · linarith only [h.size]
  · rw [one_mul]
    linarith only [h.time]
  rw [one_mul]
  exact_mod_cast h.mesh.trans (Nat.le_ceil (exp F.t))

theorem setup (s : Shape 1 ρ L c ω) (d : Range 1 ρ L c x m)
    (hl : Length F w ω M p R) (hg : Positive g) :
    Offset.Setup F Y w M a q p C l (Chart.price K) R (F.source (cut w.f) ω) ω g := by
  have hs := perturb h.constants s d h.packet.test h.price hg
  refine ⟨h.packet,hs,by linarith only [h.size],(Chart.price_pos h.constants.price.1).le,
    hl,h.control,h.mass,h.opening,?_,h.patch (Trial.source_zero hs) hg⟩
  linarith only [h.radius]

end Base

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Stamp
end
