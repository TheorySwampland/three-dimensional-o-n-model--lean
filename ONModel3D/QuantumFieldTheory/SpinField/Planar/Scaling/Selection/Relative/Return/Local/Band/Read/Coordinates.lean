module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Basis
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Control.Size

/-! Read the entire finite band in a radial eigenbasis. Finite cylinder
tests with vanishing coordinates have their physical vectors orthogonal
to the band, and an interior calibration realizes every coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band

open Critical Reference Stress Meet.Reading MeasureTheory
open Letter.Packet Letter.Packet.Field
open Stress.Multiple.Expansion (Modes modes)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Equator.Rigid (normalizedKernel)
open LocalTest (regular)
open Meet.Restart.Layer (supported_regular)
open Orbit.Moment (size_nonneg)
open scoped RealInnerProductSpace Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} (v : Model Q Δ m A) (T : ℝ)

abbrev ModeIndex (Q : FieldLaw 2) (Δ T : ℝ) := Fin (Module.finrank ℝ (cut Q Δ T))

def modeFrame : Modes (magneticExtension (normalizedKernel Q)) Δ T :=
  modes v.system.geometry.conformal v.system.geometry.bounded (v.system.finite T)

abbrev modeDegree (i : ModeIndex Q Δ T) : ℝ := (modeFrame v T).degree i

abbrev modeVector (i : ModeIndex Q Δ T) : space Q Δ := ((modeFrame v T).basis i).val

theorem modeDegree_range (i : ModeIndex Q Δ T) : modeDegree v T i ∈ Set.Icc (0:ℝ) T :=
  (modeFrame v T).range i

def readings : regular v.fixed →ₗ[ℝ] (ModeIndex Q Δ T → ℝ) :=
  LinearMap.pi fun i => read v ((modeFrame v T).law i)

theorem readings_controlled : Controlled (readings v T) := by
  let u (i : ModeIndex Q Δ T) (x : regular v.fixed) := ‖read v ((modeFrame v T).law i) x‖
  have h (i : ModeIndex Q Δ T) : Letter.Period.Local.Control.Bound (u i) :=
    read_controlled v ((modeFrame v T).law i)
  obtain ⟨k,p,hp,C,hC,hb⟩ :=
    Letter.Period.Local.Control.Bound.sum (I := Finset.univ) (fun i _ => h i)
  refine ⟨k,p,hp,C,hC,fun x => ?_⟩
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC (size_nonneg ..))).mpr fun i => ?_
  exact (Finset.single_le_sum (f := fun j => u j x) (fun j _ => norm_nonneg _)
    (Finset.mem_univ i)).trans (hb x)

theorem readings_local {n : ℕ} {f : (↥(box n) → A) → ℝ} {x : regular v.fixed}
    (hx : x.val = (Hilbert.tests v.q).expand (box n) f) (i : ModeIndex Q Δ T) :
    readings v T x i = (Model.ball n).val^(modeDegree v T i) *
      ⟪(v.cylinder f).read v.system,modeVector v T i⟫ :=
  read_cylinder v ((modeFrame v T).law i) hx

theorem readings_high {n : ℕ} {f : (↥(box n) → A) → ℝ} {x : regular v.fixed}
    (hx : x.val = (Hilbert.tests v.q).expand (box n) f) (hz : readings v T x = 0) :
    (v.cylinder f).read v.system ∈ (cut Q Δ T)ᗮ := by
  let z := (v.cylinder f).read v.system
  have h (i : ModeIndex Q Δ T) : ⟪z,modeVector v T i⟫ = 0 := by
    have hh := congrFun hz i
    rw [readings_local v T hx] at hh
    exact (mul_eq_zero.mp hh).resolve_left (Real.rpow_pos_of_pos (Model.ball n).property _).ne'
  refine ((cut Q Δ T).mem_orthogonal' z).mpr fun w hw => ?_
  let b := (modeFrame v T).basis
  have heq : ∑ i, b.repr ⟨w,hw⟩ i • modeVector v T i = w := by
    simpa only [map_sum,map_smul,Submodule.subtype_apply] using!
      congrArg (cut Q Δ T).subtype (b.sum_repr ⟨w,hw⟩)
  rw [← heq,inner_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [real_inner_smul_right,h,mul_zero]

theorem readings_onto (hi : Inner v T) : Function.Surjective (readings v T) := by
  choose n f hf using fun i : ModeIndex Q Δ T =>
    hi (modeVector v T i) ((modeFrame v T).basis i).property
  let t (i : ModeIndex Q Δ T) : regular v.fixed :=
    ⟨_,supported_regular v.fixed (N := n i+1)
      ((Orbit.source v.fixed).localize_expand (T := box (n i)) (Finset.Subset.refl _) (f i))⟩
  let u (i : ModeIndex Q Δ T) :=
    ((Model.ball (n i)).val^(modeDegree v T i))⁻¹ • t i
  have h i j : readings v T (u i) j = if i = j then 1 else 0 := by
    have hperp := (cut Q Δ T).inner_left_of_mem_orthogonal
      ((modeFrame v T).basis j).property (hf i)
    rw [inner_sub_left,sub_eq_zero] at hperp
    have hinner : ⟪modeVector v T i,modeVector v T j⟫ = if i = j then 1 else 0 :=
      orthonormal_iff_ite.mp (modeFrame v T).basis.orthonormal i j
    have ht : (t i).val = (Hilbert.tests v.q).expand (box (n i)) (f i) := rfl
    simp only [u,map_smul,Pi.smul_apply,smul_eq_mul,readings_local v T ht,hperp,hinner]
    split
    · next h₀ =>
        subst j
        rw [mul_one,inv_mul_cancel₀ (Real.rpow_pos_of_pos (Model.ball (n i)).property _).ne']
    · simp
  intro a
  refine ⟨∑ i, a i • u i,funext fun j => ?_⟩
  simp [map_sum,map_smul,h,mul_ite]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band
end
