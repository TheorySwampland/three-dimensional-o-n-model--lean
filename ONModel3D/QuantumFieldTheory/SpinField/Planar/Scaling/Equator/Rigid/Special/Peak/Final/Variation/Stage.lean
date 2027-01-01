module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Variation.Range
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Variation.Extract
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! All one-frame hypotheses for transferring the two estimates at once.
The physical partition function may be arbitrarily large. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation

open NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile (codim)
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource Pricing)
open QFTInfra.Foundation (Point)
open Source.Expansion (affine Series raw Segment)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ} {A B C R H K r M : ℝ}
    {F : Frame} {f g u ω b : Point 2 → ℝ} {P : Pricing F.ν B}
    {J : (Point 2 → ℝ) → ℝ → ℝ}

open Equator.Quiet.Profile.Transport
variable {a : Velocity}
open Equator.Quiet.Profile.Price (Hole)
open Source.Lattice (Window)
open Source.Expansion (Posted Mark Family)
open QFTInfra.LatticeMaximalCorrelation (shift)

variable {X : ℝ} {w : Window} {q : Hole} {z : Site}
open Source.Insertion (driveTest)

variable {D E m L B₀ : ℝ} {W : Point 2 → ℝ}

structure Stage (F : Frame) {B : ℝ} (P : Pricing F.ν (enlarged B))
    (w : Window) (D E m A C X : ℝ) (n : ℕ) : Prop where
  graph : Graph F.ν (enlarged B) C
  uniform : Uniform F.ν (n+1) A
  first : Arm F P w.u X
  second : Arm F P w.v X
  inner : w.v ≤ w.u
  gate : 20*w.u ≤ w.a
  range : 1 ≤ w.L
  size : Power X 1 w.L
  radius : Power X 1 D
  bound : 2000 ≤ D
  base : B ≤ D
  optical : A ≤ D
  space : 2*D ≤ E
  growth : D^100 ≤ E
  length : 6 ≤ m
  order : Power X 1 ((n+1 : ℕ):ℝ)
  volume : Power X 1 C
  point : Power X 1 P.L
  sensor : Power X 6 ((F.ρ^3)⁻¹)
  absorb : X^103 * D^100 ≤ D^(n+1)

namespace Stage

variable {Q : Pricing F.ν (enlarged B)} (s : Stage F Q w D E m A C X n)
include s

theorem scalar : IsBoundedObservable F.A := by
  obtain ⟨q,_,hq,_,_⟩ := s.first.guard 0
  have hv := q.value_bounded
  rw [hq] at hv
  simpa using hv

theorem line (h : Data F B D E m W ω g) (t : ℝ) (ht : |t| ≤ 1) :
    Ward.Regular (enlarged B) E m (affine (F.source W ω) (tangent F W ω g D) t)
      (affine ω (shrink D g) t) :=
  h.line Q.free s.uniform s.optical s.base s.bound s.space s.length t ht

theorem start (h : Data F B D E m W ω g) :
    PositiveSource (F.source W ω) (enlarged B) := by
  simpa only [affine,zero_smul,add_zero] using (s.line h 0 (by norm_num)).source

theorem segment (h : Data F B D E m W ω g) :
    Segment F (F.source W ω) (tangent F W ω g D) (enlarged B)
      (C * F.mass (F.source W ω)) := by
  have hs := h.stem Q.free s.uniform s.optical s.base s.bound
  have hc := hs.signal.compact
  have hf := s.start h
  have hr := s.first.ready
  have hp := hr.smooth
  refine ⟨Q.free,hp,hf.toCompactSource,hc,fun t ht => (s.line h t ht).source,
    fun t ht => ?_⟩
  let u := fun x => |tangent F W ω g D x|
  have hu : CompactSource u := ⟨hc.integrable.abs,hc.compact.abs⟩
  have hy := h.tangent_bound Q.free s.uniform s.optical s.base s.bound
  have hD : 1 ≤ D := by linarith only [s.bound]
  have hd := zero_le_one.trans hD
  have hm : 729*D^3 ≥ 0 := by positivity
  have hg := (s.graph.estimate rfl hr.time
    ⟨hp,by linarith only [hr.radius,hr.room,hr.small]⟩ D hD _ u hf hu (fun _ => abs_nonneg _)
    (fun x hx => by simp only [u,hs.support x hx,abs_zero]) (fun x =>
      (mul_le_mul_of_nonneg_left (hy.bound x) hm).trans (tiny s.bound).2)).1
  have hi := (s.line h t ht).source
  refine (Frame.mass_mono Q.free hp hi.toCompactSource
    (Source.Expansion.compact hf.toCompactSource hu 1) hi.nonneg ?_).trans hg
  intro x
  simp only [affine,u,Pi.add_apply,Pi.smul_apply,smul_eq_mul,one_mul]
  exact add_le_add le_rfl ((le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) ht))

theorem bench (h : Data F B D E m W ω g) :
    Bench F Q D D A C X (C*F.mass (F.source W ω)) n
      (F.source W ω) (tangent F W ω g D) ω (shrink D g) := by
  have hp := zero_lt_one.trans_le (Frame.mass_one Q.free s.first.ready.smooth
    (s.start h).toCompactSource (s.start h).nonneg)
  exact ⟨s.graph,s.segment h,mul_pos (zero_lt_one.trans_le s.graph.cost) hp,s.uniform,
    h.base s.base,h.stem Q.free s.uniform s.optical s.base s.bound,
    h.regular.optical.continuous,h.direction_smooth.continuous,h.norm s.bound,
    by linarith only [s.bound],s.radius,s.radius,s.radius.mono
      (zero_le_one.trans s.uniform.1) s.optical,s.order,s.volume,s.point,s.sensor⟩

end Stage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation
end
