module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Level.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Read.Predict
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Decay.Core
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Control.Size

/-! Separate a single exact energy in a finite physical band. The other
coordinates have distinct multipliers, and the common orthogonal
remainder has an absolutely summable orbit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band

open Critical Reference Meet.Reading Meet.Reading.Orbit
open Letter.Packet Letter.Packet.Field
open MeasureTheory
open LocalTest (regular)
open Orbit.Moment (size size_nonneg)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} (v : Model Q Δ m A) {d T : ℝ}

abbrev EnergyIndex (T d : ℝ) :=
  {i : ModeIndex Q Δ T // modeDegree v T i = d}

noncomputable instance : Fintype (EnergyIndex v T d) := Fintype.ofFinite _

def energyReadings (T : ℝ) : regular v.fixed →ₗ[ℝ] (EnergyIndex v T d → ℝ) :=
  LinearMap.pi fun i => (LinearMap.proj i.val).comp (readings v T)

theorem readings_atEnergy (hT : 3 ≤ T) (ho : Outer v T) (x : regular v.fixed) (i : ModeIndex Q Δ T) :
    readings v T (atEnergy d v x) i = (width m:ℝ)^(d-modeDegree v T i) * readings v T x i := by
  have hw := (by norm_num : (0:ℝ) < 2).trans v.wide
  rw [atEnergy,LinearMap.smul_apply,map_smul,Pi.smul_apply,smul_eq_mul,
    readings_predict v hT ho]
  rw [Real.rpow_sub hw,div_eq_mul_inv,mul_assoc]

theorem energyReadings_controlled (T : ℝ) : Controlled (energyReadings (d := d) v T) := by
  obtain ⟨k,p,hp,C,hC,h⟩ := readings_controlled v T
  refine ⟨k,p,hp,C,hC,fun x => ?_⟩
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC (size_nonneg ..))).mpr fun i => ?_
  exact (norm_le_pi_norm (readings v T x) i.val).trans (h x)

theorem energyReadings_onto (hi : Inner v T) :
    Function.Surjective (energyReadings (d := d) v T) := by
  intro a
  let b (i : ModeIndex Q Δ T) := if h : modeDegree v T i = d then a ⟨i,h⟩ else 0
  obtain ⟨x,hx⟩ := readings_onto v T hi b
  refine ⟨x,funext fun i => ?_⟩
  change readings v T x i.val = a i
  rw [hx]
  exact dite_eq_left i.property

private theorem absolute_lower (hd : d ≤ T) (x : regular v.fixed)
    (h : Absolute (fun t : ℕ => ((atEnergy T v)^t) x)) :
    Absolute (fun t : ℕ => ((atEnergy d v)^t) x) := by
  let c := (width m:ℝ)^(d-T)
  have hw : 1 < (width m:ℝ) := one_lt_two.trans v.wide
  have hc : 0 ≤ c := Real.rpow_nonneg (zero_le_one.trans hw.le) _
  have hc' : c ≤ 1 :=
    (Real.rpow_le_rpow_of_exponent_le hw.le (sub_nonpos.mpr hd)).trans_eq (Real.rpow_zero _)
  have he : atEnergy d v = c • atEnergy T v := atEnergy_scale v d T
  intro k p hp
  refine Summable.of_nonneg_of_le (fun _ => size_nonneg ..) (fun t => ?_) (h k p hp)
  change size v.fixed k p (((atEnergy d v)^t) x).val ≤
    size v.fixed k p (((atEnergy T v)^t) x).val
  rw [he,smul_pow,LinearMap.smul_apply,Letter.Period.Local.Control.size_smul,
    Real.norm_of_nonneg (pow_nonneg hc t)]
  exact mul_le_of_le_one_left (size_nonneg ..) (pow_le_one₀ hc hc')

theorem energy_split (hT : 3 ≤ T) (hd : d ≤ T) (ho : Outer v T) (hi : Inner v T)
    (ha : ∀ x, readings v T x = 0 → Absolute (fun t : ℕ => ((atEnergy T v)^t) x)) :
    ∃ U G, Letter.Center.Splits (atEnergy d v) U (row (energyReadings (d := d) v T)) G := by
  let P := atEnergy d v
  let J := energyReadings (d := d) v T
  let ι' := {i : ModeIndex Q Δ T // modeDegree v T i ≠ d}
  let B (i : ι') := (LinearMap.proj i.val).comp (readings v T)
  let γ (i : ι') := (width m:ℝ)^(d-modeDegree v T i.val)
  have hJ (x) : J (P x) = J x := by
    funext i
    change readings v T (atEnergy d v x) i.val = readings v T x i.val
    rw [readings_atEnergy v hT ho,i.property,sub_self,Real.rpow_zero,one_mul]
  have hB (i : ι') (x) : B i (P x) = γ i • B i x := readings_atEnergy v hT ho x i.val
  have hγ (i : ι') : γ i ≠ 1 := by
    have hw : (1:ℝ) < width m := (by norm_num : (1:ℝ) < 2).trans v.wide
    have hmono : StrictMono (fun t : ℝ => (width m:ℝ)^t) :=
      fun _ _ ht => Real.rpow_lt_rpow_of_exponent_lt hw ht
    intro hi'
    have hd' := hmono.injective (hi'.trans (Real.rpow_zero _).symm)
    exact i.property (sub_eq_zero.mp hd').symm
  refine split_of_kernel (P := P) (J := J) (L := B) (γ := γ) hJ
    (energyReadings_onto v hi) hB hγ fun x hx hb => ?_
  have hzero : readings v T x = 0 := by
    funext i
    by_cases h : modeDegree v T i = d
    · exact congrFun hx ⟨i,h⟩
    · exact hb ⟨i,h⟩
  let I : Module.End ℝ (regular v.fixed) := LinearMap.id
  have hI : Extends I := ⟨ContinuousLinearMap.id ℝ _,fun _ => rfl⟩
  have hExt : Extends P := atEnergy_extends v d
  exact stable (I := I) (C := I) (P := P) (J := J) (fun _ => rfl)
    (hI.compose hI) (hI.compose (hExt.compose hI))
    (energyReadings_controlled v T) hJ x hx (absolute_lower v hd x (ha x hzero))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band
end
