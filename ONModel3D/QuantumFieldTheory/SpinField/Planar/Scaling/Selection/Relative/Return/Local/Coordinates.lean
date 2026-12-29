module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Mode
import Mathlib.Tactic.Linarith

/-! All energies through three have physical readings on the regular
letter space. These readings use the full radial eigenspace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local

open Critical Reference Stress Meet.Reading Meet.Reading.Orbit
open Letter.Packet Letter.Packet.Field
open Letter.Packet.Field.Low (band Inner Outer Observation)
open Letter.Packet.Field.Annulus (High fraction)
open Stress.Multiple.Expansion (Modes modes)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Equator.Rigid (normalizedKernel)
open LocalTest (regular reverse)
open Meet.Restart.Layer (supported_regular)
open Orbit.Moment (size)
open scoped RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} (v : Model Q Δ m A)

abbrev ModeIndex (Q : FieldLaw 2) (Δ : ℝ) := Fin (Module.finrank ℝ (band Q Δ))

def modeFrame : Modes (magneticExtension (normalizedKernel Q)) Δ 3 :=
  modes v.system.geometry.conformal v.system.geometry.bounded (v.system.finite 3)

abbrev modeDegree (i : ModeIndex Q Δ) : ℝ := (modeFrame v).degree i

abbrev modeVector (i : ModeIndex Q Δ) : space Q Δ := ((modeFrame v).basis i).val

theorem modeDegree_range (i : ModeIndex Q Δ) : modeDegree v i ∈ Set.Icc (0:ℝ) 3 :=
  (modeFrame v).range i

variable {v}

theorem observe_mode (he : Outer v) (i : ModeIndex Q Δ) :
    Nonempty (Observation v (modeDegree v i) (modeVector v i)) := by
  obtain ⟨e⟩ := he (modeVector v i) ((modeFrame v).basis i).property
  refine ⟨⟨e,(modeDegree_range v i).2,(modeFrame v).law i,?_⟩⟩
  intro n f k hk
  cases k with
  | zero =>
    rw [pow_zero] at hk
    linarith only [hk,Nat.cast_nonneg (α := ℝ) n]
  | succ k =>
    exact (Low.tree v e.remote e.f f k hk).trans (e.integral f hk)

def readings (he : Outer v) : regular v.fixed →ₗ[ℝ] (ModeIndex Q Δ → ℝ) :=
  LinearMap.pi fun i => ((observe_mode he i).some).read

theorem readings_controlled (he : Outer v) : Controlled (readings he) := by
  let a (i : ModeIndex Q Δ) := (observe_mode he i).some
  let C := ∑ i, (a i).cost
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => (a i).cost_nonneg
  refine ⟨3,2,le_rfl,C,hC,fun x => ?_⟩
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC (Moment.size_nonneg ..))).mpr fun i => ?_
  exact ((a i).read_bound x).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := fun j => (a j).cost) (fun j _ => (a j).cost_nonneg)
      (Finset.mem_univ i)) (Moment.size_nonneg ..))

theorem readings_predict (he : Outer v) (x : regular v.fixed) (i : ModeIndex Q Δ) :
    readings he (reverse v.estimates x) i = (fraction m).val^(modeDegree v i) * readings he x i := by
  have hwidth : 0 < (width m:ℝ) := zero_lt_two.trans v.wide
  change ((observe_mode he i).some).read (reverse v.estimates x) =
    ((width m:ℝ)⁻¹)^(modeDegree v i) * ((observe_mode he i).some).read x
  rw [Real.inv_rpow hwidth.le,((observe_mode he i).some).predict]

theorem readings_local (he : Outer v) {n : ℕ} {f : (↥(box n) → A) → ℝ} {x : regular v.fixed}
    (hx : x.val = (Hilbert.tests v.q).expand (box n) f) (i : ModeIndex Q Δ) :
    readings he x i = (Model.ball n).val^(modeDegree v i) * ⟪(v.cylinder f).read v.system,modeVector v i⟫ :=
  ((observe_mode he i).some).local_read hx

theorem readings_high (he : Outer v) {n : ℕ} {f : (↥(box n) → A) → ℝ} {x : regular v.fixed}
    (hx : x.val = (Hilbert.tests v.q).expand (box n) f) (hz : readings he x = 0) :
    High v.system (v.cylinder f) := by
  let z := (v.cylinder f).read v.system
  have h (i : ModeIndex Q Δ) : ⟪z,modeVector v i⟫ = 0 := by
    have hh := congrFun hz i
    rw [readings_local he hx] at hh
    exact (mul_eq_zero.mp hh).resolve_left (Real.rpow_pos_of_pos (Model.ball n).property _).ne'
  change z ∈ (band Q Δ)ᗮ
  refine ((band Q Δ).mem_orthogonal' z).mpr fun w hw => ?_
  let b := (modeFrame v).basis
  have heq : ∑ i, b.repr ⟨w,hw⟩ i • modeVector v i = w := by
    simpa only [map_sum,map_smul,Submodule.subtype_apply] using!
      congrArg (band Q Δ).subtype (b.sum_repr ⟨w,hw⟩)
  rw [← heq,inner_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [real_inner_smul_right,h,mul_zero]

/-- Each eigenmode is calibrated in its own finite box. This gives
surjectivity without requiring the low energies to coincide. -/
theorem readings_onto (he : Outer v) (hi : Inner v) : Function.Surjective (readings he) := by
  classical
  choose n f hf using fun i : ModeIndex Q Δ =>
    hi (modeVector v i) ((modeFrame v).basis i).property
  let t (i : ModeIndex Q Δ) : regular v.fixed :=
    ⟨_,supported_regular v.fixed (N := n i+1)
      ((source v.fixed).localize_expand (T := box (n i)) (Finset.Subset.refl _) (f i))⟩
  let u (i : ModeIndex Q Δ) :=
    ((Model.ball (n i)).val^(modeDegree v i))⁻¹ • t i
  have h u₁ u₂ : readings he (u u₁) u₂ = if u₁ = u₂ then 1 else 0 := by
    have hperp := (band Q Δ).inner_left_of_mem_orthogonal
      ((modeFrame v).basis u₂).property (hf u₁)
    rw [inner_sub_left,sub_eq_zero] at hperp
    have hinner : ⟪modeVector v u₁,modeVector v u₂⟫ = if u₁ = u₂ then 1 else 0 :=
      orthonormal_iff_ite.mp (modeFrame v).basis.orthonormal u₁ u₂
    have ht : (t u₁).val = (Hilbert.tests v.q).expand (box (n u₁)) (f u₁) := rfl
    simp only [u,map_smul,Pi.smul_apply,smul_eq_mul,readings_local he ht,hperp,hinner]
    split
    · next h₀ =>
        subst u₂
        rw [mul_one,inv_mul_cancel₀ (Real.rpow_pos_of_pos (Model.ball (n u₁)).property _).ne']
    · simp
  intro a
  refine ⟨∑ i, a i • u i,funext fun j => ?_⟩
  simp [map_sum,map_smul,h,mul_ite]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local
end
