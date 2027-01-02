module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Signal
import Mathlib.Tactic.Positivity

/-! Bound the normalized Jacobian of the common detector by its finite directional interpolation formula. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent

open Filter Finset MeasureTheory NonGaussian Reference Asymptotics
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Critical
open Meet (window PositiveScale depth)
open Meet.Reading (positive Hilbert)
open Chain.Scale.Report.Gain.Carrier.Balance (display)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (chain)
open Selection.Letter.Packet.Field (Model)
open Actual.Jet (Fields Laws)
open Actual.Residual (slice slot after)
open Actual.Overlap (Setting)
open Actual.Overlap.Neighbor (Position)
open Real (exp)
open scoped Classical Topology

local notation "Time" => ℕ × ℤ

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m : ℕ} {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m A}
    {g l : Filter ℕ} {w y : ℕ → ℝ} {Z : ℕ → Letters A} {D : Detector A X}
    {κ : ℝ} {hκ : 0 < κ} {r : Route A (Recovery.Letter.Word A m)} {f : ℕ → Update.Layers A}
    {S j : ℕ → ℕ} {χ : ∀ s, ℕ → X → Reverse.Row A (S s)}
    (p : Profile v g w Z D hκ r f S χ)

open Actual.Overlap
open Actual.Update.Power (Form extract)
open Actual.Overlap.Neighbor (signal firstRow reset)

variable {n : ℕ} {x : ℕ → X} {ξ : X}

open Module
variable [FiniteDimensional ℝ X]

def tangent (j : ℕ → ℕ) (x : ℕ → X) (ξ : X) (y : ℕ → ℝ) (n s : ℕ) :=
  vector (y s) (change p j x ξ y n s) n

theorem sample (hj : Tendsto j l g) (hy : PositiveScale l y)
    (hpush : Overlap.Pushed l y j v.interior p.R p.F)
    (hx : ∀ᶠ s in l, ‖x s‖ ≤ 1/2) (hξ : ‖ξ‖ ≤ 1) (i : Fin (n+1)) :
    ∃ C : ℝ, ∀ᶠ s in l,
      ‖(y s^8)⁻¹ • change p j x ξ y n s (step n*i.val)‖ ≤ C := by
  have hx' : ∀ᶠ s in l, ‖x s + (step n*i.val) • ξ‖ ≤ 1 :=
    hx.mono fun _ h => inside h hξ (mem_range.mpr i.isLt)
  obtain ⟨C,hC⟩ := scan_price p hj hy hpush hx' n
  refine ⟨C,?_⟩
  filter_upwards [hC,hy.pos] with s hC hp
  rw [change,reset,smul_smul,← mul_inv,← pow_add,norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ (y s^(8+8))⁻¹),
    inv_mul_le_iff₀ (pow_pos hp _),mul_comm (y s^(8+8)) C]
  exact hC

theorem bounded (hj : Tendsto j l g) (hy : PositiveScale l y)
    (hpush : Overlap.Pushed l y j v.interior p.R p.F)
    (hx : ∀ᶠ s in l, ‖x s‖ ≤ 1/2) (hξ : ‖ξ‖ ≤ 1) (n : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ᶠ s in l, ‖tangent p j x ξ y n s‖ ≤ C := by
  let w := Update.Power.weight n 1
  choose C hC using fun i : Fin (n+1) => sample p hj hy hpush hx hξ i
  refine ⟨|(step n)⁻¹| * ∑ i, |w i.val| * |C i|,by positivity,?_⟩
  filter_upwards [eventually_all.mpr hC] with s hC
  rw [tangent,vector,(curve p j x ξ y n s).first (step_pos n).ne',smul_comm,
    norm_smul,Real.norm_eq_abs,← Fin.sum_univ_eq_sum_range,smul_sum]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans (sum_le_sum fun i _ => ?_))
    (abs_nonneg _)
  rw [smul_comm,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((hC i).trans (le_abs_self _)) (abs_nonneg _)

theorem coefficients {I : Type} [Fintype I] (B : Basis I ℝ X)
    (hj : Tendsto j l g) (hy : PositiveScale l y)
    (hpush : Overlap.Pushed l y j v.interior p.R p.F)
    (hx : ∀ᶠ s in l, ‖x s‖ ≤ 1/2) (hξ : ‖ξ‖ ≤ 1) (n : ℕ) (i : I) :
    Bounded l (fun s => B.repr (tangent p j x ξ y n s) i) := by
  obtain ⟨C,hC,he⟩ := bounded p hj hy hpush hx hξ n
  let L := (B.coord i).toContinuousLinearMap
  refine ⟨‖L‖*C,by positivity,he.mono fun s hs => ?_⟩
  change |L _| ≤ _
  rw [← Real.norm_eq_abs]
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hs (norm_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent
end
