module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Rim.Normalize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Chart.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Invert.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Physical
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Disk.Arm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! For a point on either side of a circular seam, the charge of a
cap against the exterior of a surrounding disk is bounded by a
constant times the square root of the ratio of the two radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Rim

open Set Metric Filter MeasureTheory Real
open Loop.Time
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.Sweep (PlanarMap PlanarRigid)
open UniqueCFT.Geometry.Wedge (Motion conjugate conjugate_commutant)
open UniqueCFT.Geometry.Pulse (above below)
open UniqueCFT.Modular.Inclusion (Ground)
open Strong.Opening (frameCharge)
open scoped ENNReal Topology Pointwise

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {Ω : H}
    {τ : ℕ → ℝ} {V : Filter Light.Index} {U : Ultrafilter ℕ}
    {X Y N A B F : Set ℂ} {b c p z : ℂ} {s r t d R : ℝ}

open Critical Critical.Interaction NonGaussian StatisticalMechanics
open Rigid.Special.Axis

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {P : FieldLaw 2} {p₀ : RealTest}

theorem power [TopologicalSpace.SeparableSpace H] [V.NeBot] (q : Lower.Source G τ V)
    (hν : IsFreeBoundaryState betaChi ν) (ht : Tendsto τ U atTop) (hV : V ≤ Light.mesh U)
    (hg : Corner.Circles G) (hm : Cell.Dilates G) : Small G := by
  obtain ⟨K,hk,h⟩ := Corner.Thin.box_power q hν ht hV
    (show (0:ℝ) < 1/128 by norm_num) (show (1:ℝ)/128 < 1/64 by norm_num)
    (show (1:ℝ)/2 < 1 by norm_num)
  obtain ⟨s,hs,hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  refine ⟨min (s/3) (1/1024),K*3^((1:ℝ)/2)+1,
    lt_min (div_pos hs (by norm_num)) (by norm_num),by positivity,?_⟩
  intro p b R r t hp hr hR h₁ h₂ N hN
  have hd := (div_lt_iff₀ hr).mpr h₂
  have h₃ := (lt_min_iff.mp hd).1
  have h₄ := (lt_min_iff.mp hd).2
  have h₅ := div_pos h₁ hr
  have h₆ : 3*(t/r) ∈ Ioo 0 s := ⟨by positivity,by linarith only [h₃]⟩
  refine (normalize q hg hm hp hr hR h₁ h₄ hN).trans ((hb h₆).trans ?_)
  apply ENNReal.ofReal_le_ofReal
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) h₅.le,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right one_pos.le) (by positivity)

theorem actual (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p₀ ≠ 0) :
    OnSource hν hS hp P (fun G _ _ _ => Small G) := by
  intro hP Δ hs hc t ht hl hn U hu W hW ρ hρ x X r ha G K hD hY
  have hg := Corner.circles hν hS hp hP Δ hs hc t ht hl hn U hu W hW ρ hρ x X r K hD hY
  let q := MagneticNet.Disk.source hν hS ha hl hn hu hW ht (fun n => Real.exp_neg (t n)) K
  let : TopologicalSpace.SeparableSpace
      (Light.Plane.Hilbert hν (Light.Plane.nested_le U hW) (ht.mono_left hu)) :=
    Recovery.Plane.Physical.separable hν hS ha hl hn hu hW ht fun n => Real.exp_neg (t n)
  exact power q hν (ht.mono_left hu) (Light.Plane.nested_le U hW) hg
    (Dilation.physical_planar hν hS ha hl hn hu hW ht (fun n => Real.exp_neg (t n)) K hD hY)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Rim
