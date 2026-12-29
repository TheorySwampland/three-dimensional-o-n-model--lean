module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Pair.Rate
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactTile
import Mathlib.Tactic.Positivity

/-! The stationary two-point kernel on nonzero integer displacements.
The inverse powers are applied to both labels before taking the limit.
The convergence has any prescribed geometric rate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Pair

open Critical Reference Reference.LocalTest Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup Outer)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing inducedGroup inducedSpace inducedComplete)
open Module MvPowerSeries Finset Filter
open scoped Classical Matrix Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d e : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r} {he : Outer v}
    (z : Level s he d) (w : Level s he e)
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "B" => QuotientRing (Fin r) a.drift M
local notation "Table" => Matrix (EnergyIndex v d) (EnergyIndex v e) B

def kernel (u : Site) : Table :=
  let _ := Letter.Scalar.finite_ring a.drift M
  let _ := inducedGroup Table
  limUnder atTop (atDepth z w a M u)

theorem converges {u : Site} (hu : u ≠ 0) :
    let _ := Letter.Scalar.finite_ring a.drift M
    let _ := inducedGroup Table
    Tendsto (atDepth z w a M u) atTop (𝓝 (kernel z w a M u)) := by
  let _ := Letter.Scalar.finite_ring a.drift M
  let _ := inducedGroup Table
  let _ := inducedComplete Table
  obtain ⟨C,_,hC⟩ := rate z w a M (by norm_num : (0:ℝ) < 1/2)
  have h := cauchySeq_of_le_geometric _ C (by norm_num : (1:ℝ)/2 < 1) (hC u hu)
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete h)

theorem rapid {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1) :
    let _ := Letter.Scalar.finite_ring a.drift M
    let _ := inducedGroup Table
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Site, u ≠ 0 → ∀ n : ℕ,
      dist (atDepth z w a M u n) (kernel z w a M u) ≤ C * ρ^n := by
  let _ := Letter.Scalar.finite_ring a.drift M
  let _ := inducedGroup Table
  obtain ⟨C,hC,h⟩ := rate z w a M hρ
  refine ⟨C / (1-ρ),div_nonneg hC (sub_nonneg.mpr hρ'.le),fun u hu n => ?_⟩
  rw [div_mul_eq_mul_div]
  exact dist_le_of_le_geometric_of_tendsto ρ C hρ' (h u hu) (converges z w a M hu) n

theorem coordinate {u : Site} (hu : u ≠ 0) (L : Dual ℝ Table) :
    Tendsto (fun n => L (atDepth z w a M u n)) atTop (𝓝 (L (kernel z w a M u))) := by
  let _ := Letter.Scalar.finite_ring a.drift M
  let _ := inducedGroup Table
  let _ := inducedSpace Table
  exact (L.continuous_of_finiteDimensional.tendsto _).comp (converges z w a M hu)

theorem normalize_limit {u : Site} (hu : u ≠ 0) :
    normalize z w a M (kernel z w a M (width m • u)) = kernel z w a M u := by
  let _ := Letter.Scalar.finite_ring a.drift M
  let _ := inducedGroup Table
  let _ := inducedSpace Table
  have hu' : width m • u ≠ 0 := by
    have hw : 0 < width m := Nat.cast_pos.mp (zero_lt_two.trans v.wide)
    apply norm_ne_zero_iff.mp
    rw [norm_site_smul hw]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hw.ne') (norm_ne_zero_iff.mpr hu)
  have h₁ := ((normalize z w a M).continuous_of_finiteDimensional.tendsto _).comp
    (converges z w a M hu')
  have h₂ := (converges z w a M hu).comp (tendsto_add_atTop_nat 1)
  apply tendsto_nhds_unique h₁
  refine h₂.congr fun n => ?_
  simp only [Function.comp_apply,atDepth,pow_succ' (normalize z w a M),pow_succ (width m),
    mul_smul,mul_apply_eq_comp]

theorem dilation {u : Site} (hu : u ≠ 0) :
    ((width m:ℝ)^(d+e)) • kernel z w a M (width m • u) =
      (transfer z a M)ᵀ * kernel z w a M u * transfer w a M := by
  rw [← normalize_limit z w a M hu,normalize_apply,Matrix.mul_smul,Matrix.smul_mul,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.transpose_mul,inverse_transfer,
    Matrix.transpose_one,Matrix.one_mul,Matrix.mul_assoc,inverse_transfer,Matrix.mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Pair
end
