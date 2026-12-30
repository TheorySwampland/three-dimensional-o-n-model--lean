module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Arc.Ascent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Pair.Velocity

/-! Reciprocity of the measured return map along arcs, once all correlations of neutral
labels satisfy the Ward law at order zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Pair

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet)
open Module MvPowerSeries Finset
open LocalTest (regular blend)
open Band.Path (amount amount_mono amount_nonneg pathRate pathRate_nonneg)
open Band (Frame Spectrum)
open Digit.Hole (ShiftedTail radius)
open Filter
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

open UniqueCFT.Rigidity.Arc (RealJet inducedGroup inducedSpace)

attribute [local instance] Response.jetGroup Response.jetSpace Response.jetComplete

open UniqueCFT.Rigidity.Ward (WardLaw generator pairAt)
open NonGaussian (betaChi)
open Letter.Packet.Field.Low (Outer Inner)
open Smooth (Available Label neutral Grid.point)
open Response (Conformal conformal_step arcKernel lower)
open Terminal (Column Operator)

section Generator

/-- The logarithm of a transfer, as a linear map without a norm. -/
def algebraicRate {E : Type*} [AddCommGroup E] [Module ℝ E] (τ : ℝ) (m : ℕ) (U : Module.End ℝ E) :
    Module.End ℝ E :=
  τ⁻¹ • -∑ i ∈ range m, ((1:ℝ)^(i+1)/((i:ℝ)+1)) • (1-U)^(i+1)

theorem generator_algebraic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (τ : ℝ) (m : ℕ)
    (U : E →L[ℝ] E) : (generator τ m U).toLinearMap = algebraicRate τ m U.toLinearMap := by
  have hp (k : ℕ) (x : E) : ((1-U)^k) x = ((1-U.toLinearMap)^k) x := by
    induction k generalizing x with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ (1-U) k,pow_succ (1-U.toLinearMap) k]
      exact ih _
  refine LinearMap.ext fun x => ?_
  change τ⁻¹ • -((∑ i ∈ range m, ((1:ℝ)^(i+1)/((i:ℝ)+1)) • (1-U)^(i+1)) x) =
    τ⁻¹ • -((∑ i ∈ range m, ((1:ℝ)^(i+1)/((i:ℝ)+1)) • (1-U.toLinearMap)^(i+1)) x)
  rw [_root_.sum_apply,LinearMap.sum_apply]
  congr 2
  exact sum_congr rfl fun i _ => congrArg (((1:ℝ)^(i+1)/((i:ℝ)+1)) • ·) (hp (i+1) x)

end Generator

variable {he : Outer v} {z : Level s he 3} (p : Projection z) (w : Letter.Period.Neutral s)

private theorem axis_algebraic {n : ℕ} (U : Operator (Fin r) n) (τ : ℝ) :
    Letter.Axis.rate τ U = algebraicRate τ (n+1) (U.restrictScalars ℝ) := by
  exact @generator_algebraic (Column (Fin r) n) (inducedGroup (Column (Fin r) n))
    (inducedSpace (Column (Fin r) n)) τ (n+1) _

theorem rate_axis {n : ℕ} (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n) :
    Response.rate a M w φ = LinearMap.toContinuousLinearMap
      (Letter.Axis.rate (Real.log b) (arcStep a M w φ)) := by
  have h₁ : (Response.rate a M w φ).toLinearMap =
      algebraicRate (Real.log b) (n+1) ((arcStep a M w φ).restrictScalars ℝ) := by
    have h := generator_algebraic (Real.log b) (n+1) (Response.transfer a M w φ)
    have h₃ : (Response.transfer a M w φ).toLinearMap = (arcStep a M w φ).restrictScalars ℝ :=
      LinearMap.coe_toContinuousLinearMap _
    rw [h₃] at h
    exact h
  have h₂ := h₁.trans (axis_algebraic (arcStep a M w φ) (Real.log b)).symm
  exact ContinuousLinearMap.ext fun x => LinearMap.congr_fun h₂ x

theorem conformal_arc (h : Available s) {ν : Collision.State} {S₀ : LatticeFamily} {f : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀) (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S₀ f)
    (h₀ : ∀ φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet 0, Conformal p w φ) :
    ∀ n ≤ M, ∀ ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n, Conformal p w ψ := by
  intro n
  induction n with
  | zero => exact fun _ ψ => h₀ ψ
  | succ n ih =>
    exact fun hn ψ => conformal_step p w h hν hS hf hQ hn ψ (ih (by omega) (lower a M ψ))

/-- The reciprocity of the measured return map from the Ward law at order zero. -/
theorem reciprocal_of_zero (h : Available s) {ν : Collision.State} {S₀ : LatticeFamily} {f : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀) (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S₀ f)
    (h₀ : ∀ (M : ℕ) (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet 0), Conformal p w φ) :
    ∃ H : Matrix (Fin r) (Fin r) (Letter.Period.Separated.Quotient a.drift M), H.transpose = H ∧
      H*a.measured M w.increment = (a.measured M w.increment).transpose*H ∧
        H.map (Letter.Period.Separated.residue a.experiment.zero) = 1 := by
  refine metric p a w (fun M n hn ψ => ⟨Real.log b,(Real.log_pos (Smooth.base_one v)).ne',?_⟩) hν hS hf hQ M
  let e := Grid.point (width m) 0 axisSite
  have he₁ : e ⬝ᵥ e = 1 := by
    simp only [e,Grid.point,axisSite,dotProduct,Fin.sum_univ_three,pow_zero,div_one,Pi.single_apply]
    norm_num
  have hK := conformal_arc a M p w h hν hS hf hQ (h₀ M) n hn ψ 0
  have hx := UniqueCFT.Rigidity.Ward.pair_separated he₁
  refine (two_point p a M w ψ he₁ (arcKernel a M p w ψ 2) ?_ fun x y => ?_).along
  · have h₁ := hK (pairAt e) hx (UniqueCFT.Rigidity.Ward.Velocity.balance e)
    rw [rate_axis] at h₁
    exact h₁
  · change ∑ i, ∑ j, x i*y j*arcTable p a M w ψ axisSite i j = _
    have h₂ : arcKernel a M p w ψ (1+1) (pairAt e) (Fin.cons x ![y]) = _ := Response.arc_cons p w ψ x ![y] _
    have h₃ : arcKernel a M p w ψ 2 (pairAt e) ![x,y] = arcKernel a M p w ψ (1+1) (pairAt e) (Fin.cons x ![y]) := rfl
    rw [h₃,h₂,sum_comm]
    refine (Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin r)) _ _ fun k => ?_).symm
    refine sum_congr rfl fun i _ => ?_
    have h₆ : (Fin.cons (neutral p w i) fun i : Fin 1 => neutral p w (k i) : Fin 2 → Label s) =
        Smooth.block p w i (k 0) := by
      funext l
      fin_cases l <;> rfl
    rw [h₆,← Response.point_pair,Smooth.kernel_gram a M h p w i (k 0) axis_ne,Fin.prod_univ_one]
    change y (k 0)*x i*_ = x i*y (k 0)*_
    rw [mul_comm (y (k 0))]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Pair
end
