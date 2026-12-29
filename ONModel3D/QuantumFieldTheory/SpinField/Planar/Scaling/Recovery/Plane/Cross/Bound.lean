module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Prediction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Extend.Factor

/-! Bounds for products of predictors with versions specified only
almost everywhere. The first factor will be the probability of one
row of the time-positive record. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cross

open Filter MeasureTheory
open Block.Union.Extend (Match)
open Separation.Transfer (Square)

variable {Ξ Ω : Type*} [MeasurableSpace Ξ] [m : MeasurableSpace Ω]
    {ρ : Measure Ξ} {ν : Measure Ω} {I : MeasurableSpace Ω}
    {F H : ℕ → Ξ → ℝ} {f h : Ξ → ℝ} {C : ℝ}

theorem forecast_bound [IsFiniteMeasure ν] (hi : I ≤ m)
    {X : Ω → ℝ} (hx : MemLp X 2 ν) (hb : ∀ x, |X x| ≤ C) :
    ∀ᵐ x ∂ν, |(ν[X | I]) x| ≤ C := by
  have h : (fun x => ‖X x‖) ≤ᵐ[ν] (fun _ => C) :=
    .of_forall fun x => (Real.norm_eq_abs _).trans_le (hb x)
  have hc := condExp_mono (m := I) (hx.integrable one_le_two).norm (integrable_const C) h
  rw [condExp_const hi] at hc
  filter_upwards [(norm_condExp_le X).trans hc] with x h'
  exact (Real.norm_eq_abs _).symm.trans_le h'

theorem multiply (hf : Square ρ F f) (hh : Square ρ H h)
    (hF : ∀ n, ∀ᵐ ξ ∂ρ, |F n ξ| ≤ 1) (hb : ∀ᵐ ξ ∂ρ, |h ξ| ≤ C) :
    Match ρ (fun n ξ => F n ξ * H n ξ) (fun ξ => f ξ * h ξ) := by
  let V (n : ℕ) (ξ : Ξ) := if |F n ξ| ≤ 1 then F n ξ else 0
  have he (n) : F n =ᵐ[ρ] V n := (hF n).mono fun _ h => (ite_eq_left h).symm
  have hv : Match ρ V f := Match.congr hf.limit (.of_forall he) .rfl
  have hv' (n ξ) : |V n ξ| ≤ 1 := by
    unfold V
    split
    · assumption
    simp
  have hu := hv.mul (f := V) (g := H) (G := h) hh.limit
    (fun n => (hf.varying n).ae_eq (he n)) hf.fixed hh.varying hh.fixed hv' hb
  refine hu.congr (.of_forall fun n => ?_) .rfl
  filter_upwards [he n] with ξ hξ
  exact congrArg (· * H n ξ) hξ.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cross
