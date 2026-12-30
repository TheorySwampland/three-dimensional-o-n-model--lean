module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Future
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift.Wick
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Clock

/-! An ordered product on a fixed row. Its reading uses all lattice
times accumulated from the successive positive gaps, before any
projection onto the initial time slice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open Recovery.Plane.Hole (Reading)
open Equator.Rigid.Special.Axis.Probe (measurable_value value_bound)
open Recovery.Plane (face face_le)
open Recovery.Plane.Sheet (mul mul_ae mul_norm mul_adjoint)
open Ultra

open CenterPlane
open Stiffness.Markov (lower upper)

local notation "pastInfo" => observed 2 (lower 0 0)
local notation "nextInfo" => observed 2 (upper 0 0)

open Equator.Rigid.Special.Axis
open Light.Plane (count)
open Lift (Steps Cut)

variable (t : ℕ → ℝ) (f : Cut → ℕ → Reading) (n : ℕ)

def delay (s : ℝ) : ℕ := 2 * count t s n

def record : Steps → ℕ → Config → ℝ
  | [], _, _ => 1
  | (s,k)::l, m, σ =>
    (k.c * (f k n).value (shift (Pi.single 0 ((m + delay t n s : ℕ) : ℤ)) σ)) *
      record l (m + delay t n s) σ

theorem record_shift (l : Steps) (m p : ℕ) (σ : Config) :
    record t f n l p (shift (Pi.single 0 (m : ℤ)) σ) = record t f n l (m+p) σ := by
  induction l generalizing p with
  | nil => rfl
  | cons z l ih =>
    obtain ⟨s,k⟩ := z
    have he (a : ℕ) :
        shift (Pi.single 0 (a : ℤ)) (shift (Pi.single 0 (m : ℤ)) σ) =
          shift (Pi.single 0 ((m+a : ℕ) : ℤ)) σ := by
      funext j
      simp [shift,Pi.single_add,add_assoc]
    rw [record,record,ih,he,add_assoc]

theorem measurable_record (l : Steps) (m : ℕ) : Measurable (record t f n l m) := by
  induction l generalizing m with
  | nil => exact measurable_const
  | cons z l ih =>
    obtain ⟨s,k⟩ := z
    refine (measurable_const.mul ((measurable_value (f k n)).comp ?_)).mul (ih _)
    exact Measurable.of_eval fun _ => measurable_pi_apply _

variable (β : Band)
local notation "μ" => ProbabilityMeasure.toMeasure (XY.freeState β)
local notation "E" => lpMeas ℂ ℂ face 2 μ

def profile : Steps → Lp ℂ 2 μ
  | [] => (unitVector β).val
  | (s,k)::l => (k.c:ℂ) • timeTranslate β (delay t n s)
      (multiply β (f k n) (profile l))

theorem profile_future (l : Steps) : profile t f n β l ∈ futureSpace β := by
  induction l with
  | nil =>
    rw [profile]
    obtain ⟨g,hg,h⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp (unitVector β).property
    exact mem_lpMeas_iff_aestronglyMeasurable.mpr ⟨g,hg.mono face_future,h⟩
  | cons z l ih =>
    obtain ⟨s,k⟩ := z
    rw [profile]
    exact (futureSpace β).smul_mem _ (translate_future β (multiply_mem β _ face_future ih) _)

theorem profile_ae (l : Steps) :
    ⇑(profile t f n β l) =ᵐ[μ] fun σ => (record t f n l 0 σ : ℂ) := by
  induction l with
  | nil =>
    rw [profile]
    simpa only [record,Complex.ofReal_one,unitVector] using
      UniqueCFT.Entropy.Planar.vacuum_ae face μ
  | cons z l ih =>
    obtain ⟨s,k⟩ := z
    let m := delay t n s
    let u := multiply β (f k n) (profile t f n β l)
    have hp := (shift_preserves β (Pi.single 0 (m:ℤ))).quasiMeasurePreserving
    rw [profile]
    filter_upwards [Lp.coeFn_smul (k.c:ℂ) (timeTranslate β m u),timeTranslate_ae β m u,
      hp.ae_eq_comp (multiply_ae β (f k n) (profile t f n β l)),hp.ae_eq_comp ih] with σ h₁ h₂ h₃ h₄
    simp only [Function.comp_apply] at h₂ h₃ h₄
    change u (shift (Pi.single 0 (m:ℤ)) σ) = _ at h₃
    rw [h₁,Pi.smul_apply,smul_eq_mul,h₂,h₃,h₄,record_shift,record]
    simp only [m,zero_add,add_zero,Complex.ofReal_mul,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane
end
