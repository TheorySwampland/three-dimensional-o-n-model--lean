module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Level.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Coordinates

/-! Restrict the actual low-energy readout to one level. All other
known levels have distinct step multipliers and the common remainder
has an absolutely summable orbit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local

open Critical Reference Meet.Reading Meet.Reading.Orbit
open Letter.Packet Letter.Packet.Field
open Letter.Packet.Field.Low (Inner Outer)
open Letter.Packet.Field.Annulus (fraction)
open LocalTest (regular reverse)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} {v : Model Q Δ m A} {d : ℝ}

abbrev EnergyIndex (v : Model Q Δ m A) (d : ℝ) :=
  {i : ModeIndex Q Δ // modeDegree v i = d}

noncomputable instance : Fintype (EnergyIndex v d) := Fintype.ofFinite _

def energyReadings (he : Outer v) : regular v.fixed →ₗ[ℝ] (EnergyIndex v d → ℝ) :=
  LinearMap.pi fun i => (LinearMap.proj i.val).comp (readings he)


theorem readings_atEnergy (he : Outer v) (x : regular v.fixed) (i : ModeIndex Q Δ) :
    readings he (atEnergy d v x) i = (width m:ℝ)^(d-modeDegree v i) * readings he x i := by
  have hw := (by norm_num : (0:ℝ) < 2).trans v.wide
  rw [atEnergy,LinearMap.smul_apply,map_smul,Pi.smul_apply,smul_eq_mul,readings_predict]
  change (width m:ℝ)^d * (((width m:ℝ)⁻¹)^(modeDegree v i)*readings he x i) = _
  rw [Real.inv_rpow hw.le,Real.rpow_sub hw,div_eq_mul_inv,mul_assoc]

theorem energyReadings_controlled (he : Outer v) : Controlled (energyReadings (d := d) he) := by
  obtain ⟨k,p,hp,C,hC,h⟩ := readings_controlled he
  refine ⟨k,p,hp,C,hC,fun x => ?_⟩
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC (Moment.size_nonneg ..))).mpr fun i => ?_
  exact (norm_le_pi_norm (readings he x) i.val).trans (h x)

theorem energyReadings_onto (he : Outer v) (hi : Inner v) :
    Function.Surjective (energyReadings (d := d) he) := by
  intro a
  let b (i : ModeIndex Q Δ) := if h : modeDegree v i = d then a ⟨i,h⟩ else 0
  obtain ⟨x,hx⟩ := readings_onto he hi b
  refine ⟨x,funext fun i => ?_⟩
  change readings he x i.val = a i
  rw [hx]
  exact dite_eq_left i.property

theorem energy_split (hd : d ≤ 3) (he : Outer v) (hi : Inner v)
    (h : ∀ x, readings he x = 0 →
      Absolute (fun t : ℕ => ((scaledReverse v.estimates)^t) x)) :
    ∃ U G, Letter.Center.Splits (atEnergy d v) U (row (energyReadings (d := d) he)) G := by
  let P := atEnergy d v
  let J := energyReadings (d := d) he
  let ι' := {i : ModeIndex Q Δ // modeDegree v i ≠ d}
  let B (i : ι') := (LinearMap.proj i.val).comp (readings he)
  let γ (i : ι') := (width m:ℝ)^(d-modeDegree v i.val)
  have hJ (x) : J (P x) = J x := by
    funext i
    change readings he (atEnergy d v x) i.val = readings he x i.val
    rw [readings_atEnergy he,i.property,sub_self,Real.rpow_zero,one_mul]
  have hB (i : ι') (x) : B i (P x) = γ i • B i x := readings_atEnergy he x i.val
  have hγ (i : ι') : γ i ≠ 1 := by
    have hw : (1:ℝ) < width m := (by norm_num : (1:ℝ) < 2).trans v.wide
    have hmono : StrictMono (fun t : ℝ => (width m:ℝ)^t) :=
      fun _ _ ht => Real.rpow_lt_rpow_of_exponent_lt hw ht
    intro hi'
    have hd' := hmono.injective (hi'.trans (Real.rpow_zero _).symm)
    exact i.property (sub_eq_zero.mp hd').symm
  refine split_of_kernel (P := P) (J := J) (L := B) (γ := γ) hJ
    (energyReadings_onto he hi) hB hγ fun x hx hb => ?_
  have hzero : readings he x = 0 := by
    funext i
    by_cases h : modeDegree v i = d
    · exact congrFun hx ⟨i,h⟩
    · exact hb ⟨i,h⟩
  let I : Module.End ℝ (regular v.fixed) := LinearMap.id
  have hI : Extends I := ⟨ContinuousLinearMap.id ℝ _,fun _ => rfl⟩
  have hExt : Extends P := atEnergy_extends v d
  exact stable (I := I) (C := I) (P := P) (J := J) (fun _ => rfl)
    (hI.compose hI) (hI.compose (hExt.compose hI))
    (energyReadings_controlled he) hJ x hx (atEnergy_absolute v hd x (h x hzero))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local
end
