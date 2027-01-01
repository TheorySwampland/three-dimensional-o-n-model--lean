module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Visibility.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Visibility.Difference
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Calibration
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic.Kernel
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split
import Mathlib.Tactic.Ring

/-! The scale is nonzero by the two-point function. Mixed right derivatives of the normalized exponential recover each one-colour product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Visibility

open Critical QFTInfra.Foundation Filter MeasureTheory
open Selection.Letter.Packet.Field
open Equator.Rigid (normalizedKernel normalizedLaw)
open Stress.Insertion.Radial (Good state)
open Stress.Multiple.Expansion.Window (Block)
open Stress.Shear.Net.Window (Atom Interior packet radial raw)
open Plane.Vertex (Joint unit chart)
open Uniqueness.Rank.Radial.Wall.Read (gain)
open Scalar (Test)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ c : ℝ} {a : Test Q c} {n : ℕ}
local notation "G₀" => Stress.magneticExtension (normalizedKernel Q)
local notation "E" => Uniqueness.Rank.Radial.Wall.Read.space Q Δ
local notation "μ" => ProbabilityMeasure.toMeasure (normalizedLaw Q)
variable (s : Radial.System Q Δ)


open NonGaussian (betaChi)
open Stress.Geometry.Probe (component_compact)
variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}

theorem scale_ne (d : Scalar.Law Q c Δ) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) : c ≠ 0 := by
  obtain ⟨M,W,hr,hk,_⟩ := Equator.Magnetic.reconstructs hν hS hp hQ
  have he := Rigid.scaled_pair d.unit hr.1 hk (0 : Point 2) 1 zero_ne_one
  have ht := Collision.powerKernel_pos Δ (show (0 : Point 2) ≠ 1 from zero_ne_one)
  intro hc
  rw [← he,hc,zero_pow (by decide : 2 ≠ 0),zero_mul] at ht
  exact lt_irrefl _ ht

include s in
theorem moment (Z : Radial.Ambient Q) (hc : c ≠ 0)
    (hz : ∀ g : RealTest, Upper g →
      (∫ ω, Z ω * Real.exp (Level.value (c/gain Q) g ω) ∂μ) = 0)
    (f : Fin n → RealTest) (hf : ∀ k, Upper (f k)) :
    (∫ ω, Z ω * ∏ k, ω (componentTest 0 (f k)) ∂μ) = 0 := by
  let r := c/gain Q
  let X (k : Fin n) := Level.value r (f k)
  have he (k) : MemLp (fun ω => Real.exp |2 * n * X k ω|) 2 μ := by
    let g := (2 * n * r) • componentTest (N := 2) 0 (f k)
    have hg : HasCompactSupport ⇑g :=
      (component_compact 0 (hf k).compact).smul_left (f := fun _ => 2 * n * r)
    refine (Stress.Shear.Net.Law.memLp_exp s.regular hg).ae_eq (.of_forall fun ω => ?_)
    unfold g
    rw [map_smul,smul_eq_mul,mul_assoc]
    rfl
  have hh : (∫ ω, Z ω * ∏ k, X k ω ∂μ) = 0 := by
    refine product Z X (Lp.memLp Z) (fun _ => Level.value_measurable _ _) he ?_
    intro t ht F
    let g := t • ∑ k ∈ F, f k
    have hg : Upper g := (Upper.sum hf F).smul ht.le
    have heq (ω : Field 2) : ∑ k ∈ F, t * X k ω = Level.value r g ω := by
      rw [Level.value_smul,Level.value_sum,Finset.mul_sum]
    simp_rw [heq]
    exact ⟨(Lp.memLp Z).integrable_mul (Ward.packet_mem s c g hg.compact),hz g hg⟩
  have heq (ω : Field 2) : Z ω * ∏ k, X k ω =
      r^n * (Z ω * ∏ k, ω (componentTest 0 (f k))) := by
    change Z ω * (∏ k, r * ω (componentTest 0 (f k))) = _
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    ring
  simp_rw [heq] at hh
  rw [integral_const_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ (div_ne_zero hc s.positive.ne'))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Visibility
end
