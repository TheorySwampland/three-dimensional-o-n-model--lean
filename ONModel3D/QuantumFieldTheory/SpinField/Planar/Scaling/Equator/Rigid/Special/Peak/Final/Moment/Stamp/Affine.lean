module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Stamp.Setup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The signed derivative can change the second aperture with only
a fifth power of the support charge in addition to the positive cost. -/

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

variable {T : ℝ}

theorem affine_loss (h : Base F Y w M a q p C l K R)
    (s : Shape 1 ρ L c ω) (d : Range 1 ρ L c x m)
    (hl : Length F w ω M p R) (hs : Signed g R)
    (hD : Offset.Delta Y T) (hv : v ∈ Icc w.v w.u) (h₂ : v^2 ≤ l)
    (hj : ∀ z, |J z| ≤ 1) (i : Fin 3) :
    let f := F.source (cut w.f) ω
    |derivative F (widen w v) a f ω J i g - derivative F w a f ω J i g| ≤
      2*T*R^106*v^(Y.σ/4) := by
  intro f
  obtain ⟨u,u',hu,hu',h₀⟩ := hs.split
  have h₁ := hD rfl (h.setup s d hl hu) h.bound hv h₂ J hj i
  have h₃ := hD rfl (h.setup s d hl hu') h.bound hv h₂ J hj i
  have hf : CompactSource f := (Chart.positive h.constants s d h.packet.test).toCompactSource
  have hc (b : Window) := derivative_sub (w := b) (J := J) (i := i) (a := a) (ω := ω) h.smooth_pos h.bound hf hu.source.toCompactSource hu'.source.toCompactSource
    (R^5)
  rw [h₀,hc (widen w v),hc w,← mul_sub,sub_sub_sub_comm,abs_mul,abs_of_nonneg
    (pow_nonneg (zero_le_one.trans h.large) 5)]
  exact (mul_le_mul_of_nonneg_left ((abs_sub ..).trans (add_le_add h₁ h₃))
    (pow_nonneg (zero_le_one.trans h.large) _)).trans_eq (by ring)

theorem Positive.zero : Positive 0 := by
  refine ⟨⟨⟨integrable_zero _ _ _,HasCompactSupport.zero⟩,fun y =>
    ⟨le_rfl,zero_le_one⟩⟩,fun y => ?_,fun y z _ => ?_⟩
  · exact inv_nonneg.mpr (pow_nonneg (depth_pos y).le _)
  simp only [Pi.zero_apply,sub_zero,abs_zero]
  positivity

theorem marked_loss (h : Base F Y w M a q p C l K R)
    (s : Shape 1 ρ L c ω) (d : Range 1 ρ L c x m)
    (hl : Length F w ω M p R) (hv : v ∈ Icc w.v w.u)
    (hj : ∀ z, |J z| ≤ 1) (i : Fin 3) (e : Endpoint.Mode) :
    let f := F.source (cut w.f) ω
    |Endpoint.read F (widen w v) a f ω J i e - Endpoint.read F w a f ω J i e| ≤
      R^100*v^(Y.σ/2) := by
  intro f
  have ht := ((h.setup s d hl Positive.zero).rates hv hj i e).2 0
    (by norm_num : (0:ℝ) ∈ Icc 0 (1/2))
  have hf : 0 < F.mass (F.source (cut w.f) ω) :=
    Source.Insertion.mass_pos (Frame.covered_weight h.smooth_pos
      (Chart.positive h.constants s d h.packet.test).toCompactSource)
  simpa only [Offset.gap,partition,affine,zero_div,zero_smul,add_zero,div_self
    (pow_ne_zero 2 hf.ne'),mul_one] using ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Stamp
end
