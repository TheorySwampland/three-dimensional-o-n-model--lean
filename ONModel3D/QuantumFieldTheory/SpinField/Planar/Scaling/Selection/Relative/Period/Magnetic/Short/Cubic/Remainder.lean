module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Change
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The tail of the ordinary cluster expansion tends to zero after restoring the leg units and compensating the cubic decay. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Cubic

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


open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue residue_nil)
open Letter.Period.Magnetic.Germ (WeakBound)
open Band (EnergyIndex levels)

local notation "ρ" => residue a.drift M a.experiment.zero
local notation "γ" => ((width m:ℝ)^3)

theorem fourth (h : Available s) (P : Fin q → Label s) (O : Fin p → Label s)
    {x : Cloud q} {y : Cloud p} (hx : Function.Injective x) (hy : Function.Injective (origin y)) :
    ∀ᶠ T in atTop, ∀ V : Spectrum s T, WeakBound (fun n : ℕ => ((b^4)^n:ℝ) •
      (direct a M P O (smaller m n x) y - expansion a M V P O (smaller m n x) y)) := by
  let _ := Letter.Scalar.finite_ring a.drift M
  have hb := one_pos.trans (Smooth.base_one v)
  refine weak_all (V := fun T => Spectrum s T) fun L => ?_
  obtain ⟨T₀,h₀⟩ := bound a M h P O hx hy 4 L
  filter_upwards [eventually_ge_atTop T₀] with T hT V
  obtain ⟨C,_,hv⟩ := h₀ T hT V
  refine ⟨C,?_⟩
  filter_upwards [hv] with n hn
  rw [map_smul,smul_eq_mul,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ (b^4)^n)]
  refine (mul_le_mul_of_nonneg_left hn (by positivity)).trans_eq ?_
  rw [mul_left_comm,← mul_pow,mul_inv_cancel₀ (by positivity),one_pow,mul_one]

theorem along {l : ℕ} (hl : 0 < l) : Tendsto (fun n : ℕ => l*n) atTop atTop :=
  tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hl) tendsto_id

theorem remainder (h : Available s) (P : Fin q → Label s) (O : Fin p → Label s)
    {x : Cloud q} {y : Cloud p} (hx : Function.Injective x) (hy : Function.Injective (origin y))
    {t : B} (ht : ρ t = b^(-Δ)) (hΔ : 0 < Δ) {l : ℕ} (hl : 0 < l) :
    ∀ᶠ T in atTop, ∀ V : Spectrum s T, ∀ μ : Dual ℝ B, Tendsto
      (fun n : ℕ => μ (γ^(l*n) • ((t^q)^(l*n) *
        (direct a M P O (smaller m (l*n) x) y -
          expansion a M V P O (smaller m (l*n) x) y)))) atTop (𝓝 0) := by
  let _ := Letter.Scalar.finite_ring a.drift M
  have hb := Smooth.base_one v
  have hb₀ := one_pos.trans hb
  filter_upwards [fourth a M h P O hx hy] with T hT V μ
  obtain ⟨C,hC⟩ := weak_product (powers a M t ht hΔ q) (hT V) μ
  have ht₀ := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (inv_pos.mpr hb₀).le (inv_lt_one_of_one_lt₀ hb)).mul_const C).comp (along hl)
  rw [zero_mul] at ht₀
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) ht₀)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hC (l*n)) (by positivity : 0 ≤ b⁻¹^(l*n)))
  rw [Real.norm_eq_abs,← abs_of_pos (pow_pos (inv_pos.mpr hb₀) (l*n)),← abs_mul,
    ← smul_eq_mul (b⁻¹^(l*n)),← map_smul]
  dsimp only
  rw [mul_smul_comm,smul_smul,← mul_pow,show b⁻¹*b^4 = γ by
    rw [pow_succ',inv_mul_cancel_left₀ hb₀.ne']]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Cubic
end
