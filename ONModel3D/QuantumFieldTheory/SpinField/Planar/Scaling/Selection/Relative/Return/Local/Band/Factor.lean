module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Digit.Resonance
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Digit.Resonance

/-! At any finite order the left action at a given physical energy
factors through its exact spectral projection. Neither the cutoff
nor the radial basis has to coincide between the two presentations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band

open Critical Reference Module MvPowerSeries
open Reference.Action Reference.Action.Series
open Letter.Packet Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period.Mark.Shift (lift_level)
open Letter.Center (reading)
open LocalTest (regular)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Matrix

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ T d : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "I" => EnergyIndex v T d

open Finset IsLocalRing

variable {z : Frame s T d} (p : Rows z)
    {E : Type} [CommRing E] [Algebra ℝ E] (φ : MvPowerSeries (Fin r) ℝ →ₐ[ℝ] E)
    {M : ℕ} (ht : maximalIdeal (MvPowerSeries (Fin r) ℝ)^(M+1) ≤ RingHom.ker φ.toRingHom)

include ht

set_option maxHeartbeats 800000 in
theorem Rows.factor (hT : 3 ≤ T) (hd : d ≤ T) (ho : Outer v T) (hi : Inner v T)
    {ι : Type} [Fintype ι] (D : ι → Test →ₗ[R] R) (H : Matrix ι ι R)
    (hH : ∀ i j, constantCoeff (H i j) = 0)
    (hD : ∀ i x, φ (D i (rescale s d x)) =
      φ (D i x) + ∑ j, φ (H i j) * φ (D j x))
    (i : ι) (x : Test) :
    φ (D i x) = ∑ j, φ (D i (z.column j)) * φ (p.row j x) := by
  obtain ⟨U,G,hG⟩ := energy_split v hT hd ho hi (absolute v hT)
  have hU (j : I) : term 0 (z.column j) = U j := by
    apply sub_eq_zero.mp
    refine atEnergy_fixed_eq_zero v hT hd ho _ ?_ ?_
    · funext k
      change Letter.Packet.row (energyReadings (d := d) v T) k (term 0 (z.column j) - U j) = 0
      rw [map_sub,hG.pin,← evaluate_coeff,z.normal]
      split <;> simp
    · rw [map_sub,z.base,hG.fixed]
  let Z (j : ι) := D j - (D j).comp p.operator
  have hr (j : ι) (y : Test) :
      φ (Z j (rescale s d y)) = φ (Z j y) + ∑ k, φ (H j k) * φ (Z k y) := by
    simp only [Z,LinearMap.sub_apply,LinearMap.comp_apply,map_sub]
    rw [p.commute,hD j y,hD j (p.operator y),add_sub_add_comm]
    simp only [mul_sub,sum_sub_distrib]
  have hz (j : ι) (k : I) : Z j (z.column k) = 0 := by
    simp only [Z,LinearMap.sub_apply,LinearMap.comp_apply,p.column,sub_self]
  have h : φ (Z i x) = 0 :=
    Local.Projection.vanish (α := Fin r) (ι := ι) (κ := I) (E := regular v.fixed)
      (P := atEnergy d v) (G := G) (U := U)
      (J := Letter.Packet.row (energyReadings (d := d) v T))
      (T := rescale s d) φ (M := M) ht hG (start s d)
        z.column hU Z H hH hr hz i x
  have hx : φ (D i x) = φ (D i (p.operator x)) :=
    sub_eq_zero.mp (by simpa only [Z,LinearMap.sub_apply,LinearMap.comp_apply,map_sub] using h)
  rw [hx,p.apply,map_sum,map_sum]
  exact sum_congr rfl fun j _ => by rw [map_smul,smul_eq_mul,map_mul,mul_comm]

theorem Rows.compatible (hT : 3 ≤ T) (hd : d ≤ T) (ho : Outer v T) (hi : Inner v T)
    {T' : ℝ} {z' : Frame s T' d} (q : Rows z') (i : EnergyIndex v T' d) (x : Test) :
    φ (q.row i x) = ∑ j, φ (q.row i (z.column j)) * φ (p.row j x) := by
  refine p.factor φ ht hT hd ho hi q.row z'.increment z'.zero ?_ i x
  intro j y
  simp only [q.motion,map_sum,map_add,map_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band
end
