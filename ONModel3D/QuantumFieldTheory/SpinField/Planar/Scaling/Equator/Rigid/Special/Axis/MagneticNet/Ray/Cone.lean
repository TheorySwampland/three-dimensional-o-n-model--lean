module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Source
public import UniqueCFT.Conformal.Modular.Table.AllCone
public import UniqueCFT.Conformal.Modular.Table.Pulse
public import UniqueCFT.Conformal.Sector.Propagation
import UniqueCFT.Conformal.WordVacuum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Marked experiments in units of one radius identify the square tube
with its cone at that radius. Small radii then give every depth and height. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Ray

open Set Real Filter MeasureTheory
open UniqueCFT.Geometry.Wedge UniqueCFT.Geometry.RayCut
open UniqueCFT.Modular.Inclusion UniqueCFT.Modular.Table
open UniqueCFT.Entropy.Pulse (planeNet RailMotion)
open UniqueCFT.Entropy.Sector (Rays rays_of_tube)
open UniqueCFT.Entropy.Sweep (PlanarLocal)
open UniqueCFT.Entropy.PulseWord.Algebra (Vacuum)
open Loop.Time.Lower Loop.Time.Lower.Scale
open scoped Pointwise Topology

theorem tube_scale (s r a b : ℝ) :
    exp s • tube r a b = tube (exp s*r) (exp s*a) (exp s*b) := by
  have hr := exp_pos s
  ext p
  obtain ⟨p,rfl⟩ := (MulAction.surjective₀ hr.ne' : Function.Surjective (exp s • · : Point → Point)) p
  rw [smul_mem_smul_set_iff₀ hr.ne',mem_tube,mem_tube]
  change _ ↔ 0 < exp s*r-exp s*p.1 ∧ exp s*r-exp s*p.1 < exp s*a ∧
    (exp s*p.2.1)^2 < exp s*p.2.2*(exp s*r-exp s*p.1) ∧
    (exp s*p.2.2-exp s*b)*(exp s*r-exp s*p.1) < (exp s*p.2.1)^2
  have hq := sq_pos_of_pos hr
  rw [← mul_sub,← mul_sub,mul_pow,
    show exp s*p.2.2*(exp s*(r-p.1)) = exp s^2*(p.2.2*(r-p.1)) by ring,
    show exp s*(p.2.2-b)*(exp s*(r-p.1)) = exp s^2*((p.2.2-b)*(r-p.1)) by ring,
    mul_pos_iff_of_pos_left hr,mul_lt_mul_iff_right₀ hr,mul_lt_mul_iff_right₀ hq,
    mul_lt_mul_iff_right₀ hq]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H}

private theorem regular_scale {s : ℝ}
    (h : RightRegular (fun t => G.net.alg (tube 0 t t)) (2*exp s)) :
    RightRegular (fun t => (Scale.units G.net s).alg (tube 0 t t)) (2*1) := by
  have hr := exp_pos s
  have he (t : ℝ) : (Scale.units G.net s).alg (tube 0 t t) =
      G.net.alg (tube 0 (exp s*t) (exp s*t)) := by
    rw [Scale.alg,tube_scale,mul_zero]
  have hi : (fun t => (Scale.units G.net s).alg (tube 0 t t)) '' Ioi (2*1) =
      (fun t => G.net.alg (tube 0 t t)) '' Ioi (2*exp s) := by
    ext A
    constructor
    · rintro ⟨t,ht,rfl⟩
      refine ⟨exp s*t,?_,(he t).symm⟩
      have h₁ := mul_lt_mul_of_pos_left (mem_Ioi.mp ht) hr
      exact mem_Ioi.mpr (by linarith only [h₁])
    · rintro ⟨t,ht,rfl⟩
      refine ⟨t/exp s,mem_Ioi.mpr ?_,?_⟩
      · rw [mul_one]
        exact (lt_div_iff₀ hr).mpr ht
      · dsimp only
        rw [he,mul_div_cancel₀ _ hr.ne']
  unfold RightRegular at h ⊢
  rw [hi]
  change IsGLB _ ((Scale.units G.net s).alg (tube 0 (2*1) (2*1)))
  rw [he,mul_one,mul_comm (exp s) 2]
  exact h

variable [TopologicalSpace.SeparableSpace H]

theorem cone_of_unit (K : Kinematics G) (D : CutData K.system) (v : Vacuum G.vacuum)
    (hm : PlanarLocal (planeNet G.net)) (V : RailMotion G.net G.vacuum 0) {s : ℝ}
    (hr : RightRegular (fun t => G.net.alg (tube 0 t t)) (2*exp s))
    (h : ∃ b : ℝ, 0 < b ∧ b ≤ 1/8 ∧
      ∀ m : ℕ, Nonempty (Marked (Scale.kinematics K s).system 1 (plateau b m))) :
    G.net.alg (tube (2*exp s) (2*exp s) (2*exp s)) = G.net.cut (quad (2*exp s)⁻¹) := by
  obtain ⟨b,hb,hb',hn⟩ := h
  have hc := physical_cone (Scale.kinematics K s) v (Scale.cutData D s) (Scale.planar hm s)
    one_pos (regular_scale hr) hb hb' fun m => (hn m).map fun p =>
      p.physical (Scale.motion (Scale.translated_motion K V (exp s))) v.unit
  change (Scale.units G.net s).alg _ = (Scale.units G.net s).cut _ at hc
  rw [Scale.alg,tube_scale,Scale.profile] at hc
  have hp : dilation (exp s) (quad (2*1)⁻¹) = quad (2*exp s)⁻¹ := by
    funext y
    rw [dilation,quad_apply,quad_apply]
    have := (exp_pos s).ne'
    field_simp
  rwa [hp,mul_one,mul_comm (exp s) 2] at hc

/-- Marked experiments at almost every radius remove all ray heights of the net. -/
theorem rays_of_unit {T : Translation H} (hT : T.Covariant G.net.alg)
    (K : Kinematics G) (D : CutData K.system) (v : Vacuum G.vacuum)
    (hm : PlanarLocal (planeNet G.net)) (V : RailMotion G.net G.vacuum 0)
    (h : ∀ᵐ s : ℝ, ∃ b : ℝ, 0 < b ∧ b ≤ 1/8 ∧
      ∀ m : ℕ, Nonempty (Marked (Scale.kinematics K s).system 1 (plateau b m))) : Rays G := by
  have hj := countable_jump (M := fun t => G.net.alg (tube 0 t t))
    fun _ _ h => G.net.mono (tube_mono h h)
  have hreg : ∀ᵐ s : ℝ, RightRegular (fun t => G.net.alg (tube 0 t t)) (2*exp s) :=
    ae_iff.mpr ((hj.preimage (show Function.Injective fun s : ℝ => 2*exp s from
      (mul_right_injective₀ two_ne_zero).comp exp_injective)).measure_zero _)
  apply rays_of_tube hT
  intro a b ha hb
  have hd : 0 < min a b/2 := half_pos (lt_min ha hb)
  have hne : volume (Iio (log (min a b/2))) ≠ 0 := by
    rw [Real.volume_Iio]
    exact ENNReal.top_ne_zero
  obtain ⟨s,hs,hr,hh⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hne
    (ae_restrict_of_ae (hreg.and h))
  have he := (lt_log_iff_exp_lt hd).mp (mem_Iio.mp hs)
  exact cone_of_small_square K ha hb (exp_pos s) (by linarith only [he])
    (cone_of_unit K D v hm V hr hh)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Ray
