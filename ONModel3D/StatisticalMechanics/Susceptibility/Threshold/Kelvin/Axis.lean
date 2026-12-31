module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Kelvin.Bump
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Pairing.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Measurement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Primary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Insert.Coordinate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Relate the Euclidean half-radius point to the exact lattice axis.
The ordinary spin correlation uses both magnetic colors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Kelvin

open QuantumFieldTheory.SpinField Critical Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open Planar.Stress Planar.Stress.Geometry
open Planar.Stress.Shear.Net.Window (Atom)
open scoped Topology
open Planar.Scaling Planar.Scaling.Thermal
open NonGaussian (betaChi)
open NonGaussian.Threshold (axial)
open Uniqueness (Realizes)
open Uniqueness.Rank.Radial.Wall.Read (gain observation)
open Equator.Rigid.Special (primaryLaws)
open Equator.Law (dimension)
open Planar.Recovery.Layer.Match.Sphere (unit)

variable {ν : Bond.State} {S : LatticeFamily} {f : RealTest} {u s : ℕ → ℕ}
    {Q : FieldLaw 2} {z : Point 2} {r : ℝ}

open QFTInfra.CFT
open Dose.Leg (signed)
open Dose.Leg.Insert (site)

theorem axis_position {m n : ℕ} (hn : 0 < n) (he : n = 2*m) (j : Fin 3) :
    position (reciprocal n hn) (Pi.single j (m:ℤ)) = site j := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (by omega)
  funext k
  by_cases h : k = j
  · subst k
    simp only [position,reciprocal,Pi.single_eq_same,Int.cast_natCast,site,axis,
      Pi.smul_apply,smul_eq_mul,mul_one,he,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
  simp [position,site,axis,h]

theorem signed_position {m n : ℕ} (hn : 0 < n) (he : n = 2*m) (j : Fin 3) (b : Bool) :
    position (reciprocal n hn) (signed b (Pi.single j (m:ℤ))) = signed b (site j) := by
  rw [← axis_position hn he j]
  cases b
  · funext k
    simp [position,signed]
  rfl

def factor (ν : Bond.State) (S : LatticeFamily) (f : RealTest) (Q : FieldLaw 2)
    (a : Spacing) (m : ℕ) : ℝ :=
  gain Q * (probeUnit ν S f a).val * Pairing.unit ν m

theorem factor_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ primaryLaws ν S f)
    (h : Realizes ν S f u Q) (hu : ∀ i, u i = 2*s i) :
    Tendsto (fun i => factor ν S f Q (reciprocal (u i) (h.pos i)) (s i))
      atTop (𝓝 (normal (dimension f Q))) := by
  obtain ⟨_,hg⟩ := Equator.Rigid.Growth.of_twist hν Planar.Current.bounded_twist
  have hp := hg.unit hν hS hf hQ.1
  have hh : 0 < gain Q := inv_pos.mpr (Real.sqrt_pos.mpr hp)
  have hs := (Equator.Rigid.Special.Radial.primary_dimension hν hS hf hQ).1
  have hr : Tendsto (fun i => (s i:ℝ) / u i) atTop (𝓝 (1/2)) := by
    refine tendsto_const_nhds.congr fun i => ?_
    have hi := h.pos i
    have hsi : 0 < (s i:ℝ) := Nat.cast_pos.mpr (by have := hu i; omega)
    rw [hu i,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
  have hhalf : (0:ℝ) < 1/2 := by norm_num
  have ht := Equator.Rigid.tendsto_axial hν hS hf h.pos h.strict.tendsto_atTop h.limit.1 hhalf hr
  rw [Equator.Rigid.line_of_scales hν hS hf h.cluster hs _ hhalf] at ht
  have ha := ht.const_mul (gain Q ^ 2)
  have he : gain Q ^ 2 * (2 * (Equator.Rigid.line Q 1 * (1/2:ℝ)^(-2*dimension f Q))) =
      normal (dimension f Q)^2 := by
    rw [normal,mul_pow,Real.sq_sqrt zero_le_two,← Real.rpow_mul_natCast hhalf.le,
      show -dimension f Q * ↑(2:ℕ) = -2 * dimension f Q by push_cast; ring,
      gain,inv_pow,Real.sq_sqrt hp.le]
    field_simp
  rw [he] at ha
  have hm := ha.sqrt
  rw [Real.sqrt_sq (normal_pos _).le] at hm
  refine hm.congr fun i => ?_
  have hu' := (probeUnit ν S f (reciprocal (u i) (h.pos i))).property
  rw [Equator.Rigid.factor,← mul_assoc,← mul_pow,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (mul_pos hh hu').le]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Kelvin
end
