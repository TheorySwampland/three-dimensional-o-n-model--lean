module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Bound
import Mathlib.Tactic.Positivity

/-! Use a single cutoff for the weighted remainders in every
coordinate, and include the factor for the units of the original
input legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Rigidity.Arc (QuotientRing)
open Module MvPowerSeries Finset Filter
open Selection.Return.Local
open LocalTest (regular blend)
open Band (Spectrum)
open Smooth (Available Label Region Mesh sites separated positions columnLabel output outputKernel kernel batch)
open Product (indices groupedSeries joint)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)

variable {p q : ℕ} {T : ℝ}
open Letter.Period.Magnetic.Germ (WeakBound)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue residue_nil)

theorem powers (t : B) (ht : residue a.drift M a.experiment.zero t = b^(-Δ))
    (hΔ : 0 < Δ) (q : ℕ) : WeakBound (fun n : ℕ => (t^q)^n) := by
  have hs := Smooth.base_one v
  have hb := one_pos.trans hs
  have hp := weak_power _ (residue_nil a.drift M a.experiment.zero)
    (show 0 < residue a.drift M a.experiment.zero t by rw [ht]; positivity)
    (by rw [ht]; exact Real.rpow_lt_one_of_one_lt_of_neg hs (neg_lt_zero.mpr hΔ))
  intro L
  obtain ⟨C,hC⟩ := hp L
  refine ⟨C,fun n => ?_⟩
  dsimp only
  rw [← pow_mul]
  exact hC _

theorem weak_cut (h : Available s) (P : Fin q → Label s) (O : Fin p → Label s)
    {x : Cloud q} {y : Cloud p} (hx : Function.Injective x) (hy : Function.Injective (origin y))
    {α : ℝ} (hα : α ≤ 3) :
    ∀ᶠ T in atTop, ∀ V : Spectrum s T, WeakBound (fun n : ℕ => (b^α)^n •
      (direct a M P O (smaller m n x) y - expansion a M V P O (smaller m n x) y)) := by
  let _ := Letter.Scalar.finite_ring a.drift M
  have hs := Smooth.base_one v
  have hb := one_pos.trans hs
  have he : b^α * ((b:ℝ)^3)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv,div_le_one (by positivity),← Real.rpow_ofNat]
    exact Real.rpow_le_rpow_of_exponent_le hs.le hα
  refine weak_all (V := fun T => Spectrum s T) fun L => ?_
  obtain ⟨T₀,h₀⟩ := bound a M h P O hx hy 3 L
  filter_upwards [eventually_ge_atTop T₀] with T hT V
  obtain ⟨C,hC,hv⟩ := h₀ T hT V
  refine ⟨C,?_⟩
  filter_upwards [hv] with n hn
  rw [map_smul,smul_eq_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (b^α)^n)]
  refine (mul_le_mul_of_nonneg_left hn (by positivity)).trans ?_
  rw [mul_left_comm,← mul_pow]
  exact mul_le_of_le_one_right hC (pow_le_one₀ (by positivity) he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short
end
