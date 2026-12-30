module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Substitute.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Panel.Component

/-! A scalar antipodal test centered in the state where it is
read. Its magnetic and thermal units use the same integer width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Substitute

open Critical Filter MeasureTheory NonGaussian
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress Stress.Fixed
open Dose
open Dose.Scalar (Test meter remove reference)
open Heated.Insertion (Base)
open scoped Topology

variable {ν μ : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {F : Observable} {r n j k : ℕ} {A C ε : ℝ}


open Stress.Fixed.Shell (mirror)
open Heated.Insertion (centered centered_continuous centered_depends)
open Truncate (Strong high high_pow high_nonneg)
open Detect (Row)

variable {G : Observable} {R s : ℕ} {β a B : ℝ}


open XY
open Heat (cosine)
open NonGaussian.Bridge.Arm (readCharge)
open scoped InnerProductSpace

def east (k : ℕ) : Site := Pi.single 0 (k:ℤ)

def pulse (k : ℕ) : Observable := cosine (dipole (east k) (-east k))

def atom (μ : Collision.State) (k : ℕ) : Observable :=
  fun σ => pulse k σ - ∫ τ, pulse k τ ∂μ.toMeasure

def pitch (k : ℕ) := 2*k+1

def gain (ν : Collision.State) (S : LatticeFamily) (p : RealTest) (k : ℕ) :=
  (probeUnit ν S p (reciprocal (pitch k) (Nat.succ_pos _))).val ^ 2

def test (ν : Collision.State) (S : LatticeFamily) (p : RealTest) (μ : Collision.State) (k : ℕ) :=
  (Unit.p ν (pitch k) * gain ν S p k) • atom μ k

theorem pitch_pos (k : ℕ) : 0 < pitch k := Nat.succ_pos _

theorem gain_pos (ν : Collision.State) (S : LatticeFamily) (p : RealTest) (k : ℕ) :
    0 < gain ν S p k := sq_pos_of_pos (probeUnit ..).property

theorem pitch_late : Tendsto pitch atTop atTop :=
  tendsto_atTop_mono (fun k => by change k ≤ 2*k+1; omega) tendsto_id

theorem east_norm (k : ℕ) : ‖east k‖ = (k:ℝ) := by
  simp [east,Pi.norm_single]

theorem pulse_inner (k : ℕ) (σ : SpinConfiguration 2) :
    pulse k σ = ⟪(σ (east k)).val,(σ (-east k)).val⟫_ℝ := by
  rw [inner_eq]
  rfl

theorem pulse_sum (k : ℕ) (σ : SpinConfiguration 2) :
    pulse k σ = ∑ i : Fin 2, (σ (east k)).val i * (σ (-east k)).val i :=
  (Heat.Kernel.realPair_eq (east k,-east k) σ).symm.trans (Heat.Kernel.dot _ σ)

theorem pulse_continuous (k : ℕ) : Continuous (pulse k) := (cosine _).continuous

theorem atom_continuous (μ : Collision.State) (k : ℕ) : Continuous (atom μ k) :=
  (pulse_continuous _).sub continuous_const

theorem test_continuous (ν : Collision.State) (S : LatticeFamily) (p : RealTest)
    (μ : Collision.State) (k : ℕ) : Continuous (test ν S p μ k) :=
  (atom_continuous _ _).const_smul _

theorem test_depends (ν : Collision.State) (S : LatticeFamily) (p : RealTest)
    (μ : Collision.State) (k : ℕ) :
    DependsOn (test ν S p μ k) (box (pitch k / 2) : Set Site) := by
  intro σ τ he
  have h₀ : (k:ℝ) ≤ ((pitch k/2:ℕ):ℝ) := Nat.cast_le.mpr (by unfold pitch; omega)
  have h₁ : east k ∈ box (pitch k/2) := mem_box_norm.mpr ((east_norm k).trans_le h₀)
  have h₂ : -east k ∈ box (pitch k/2) := mem_box_norm.mpr (by rw [norm_neg,east_norm]; exact h₀)
  simp only [test,atom,Pi.smul_apply,pulse_inner,he _ h₁,he _ h₂]

theorem test_scalar (ν : Collision.State) (S : LatticeFamily) (p : RealTest) (k : ℕ) :
    Test ν (pitch k) (test ν S p ν k) := by
  have hs := test_depends ν S p ν k
  refine ⟨⟨.of_continuous (test_continuous ..),⟨_,hs⟩,fun O σ τ he => ?_⟩,hs,?_⟩
  · simp only [test,atom,Pi.smul_apply,pulse_inner,he,O.inner_map_map]
  have hi := (IsBoundedObservable.of_continuous (pulse_continuous k)).integrable ν
  unfold test atom
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [integral_const_mul,integral_sub hi (integrable_const _),integral_const,probReal_univ,
    one_smul,sub_self,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Substitute
end
