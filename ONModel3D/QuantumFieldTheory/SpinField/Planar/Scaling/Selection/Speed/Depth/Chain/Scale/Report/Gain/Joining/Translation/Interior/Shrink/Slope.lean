module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Shrink.Slot
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Differentiate the actual moving ordered tuple at its fixed center. Each derivative occurs once at the corresponding physical site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial

open Finset Network Network.Flow MeasureTheory
open Acceleration.Support (Fiber Space Carrier unit tensor joined stacked)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Placement (stack measurable_stack)
open Letter.Period.Magnetic.Initial.Place (stack_mem)
open Network.Flow.Mark.Tree (nodes nodes_join)
open Stress.Fixed.Construction.Mesh.Root (embed)
open scoped Classical Topology

variable {κ : Type} {G : Frame κ} {u v r : ℝ} {V Y X : Finset Site}
    {w : Flow.Family} {χ : Wide}

set_option maxHeartbeats 3600000

open Function (update_self update_of_ne)
open Acceleration.Support (point)
open Letter.Period.Magnetic.Initial (Tested)

variable {x : ∀ i : ↥V, Space G v r {i.val}}
    {y : ∀ i : ↥V, ℝ → Space G v r {i.val}}
    {R : ℝ → Table.Map (Frozen G v r V)}

local notation "basis₀" => anchors G v r V

theorem frozen_deriv (hy : ∀ i, DifferentiableAt ℝ (y i) 0) :
    HasDerivAt (fun t => frozen (fun i => y i t))
      (∑ i : ↥V, frozen (Function.update (fun i => y i 0) i (deriv (y i) 0))) 0 := by
  let z := fun t (k : Fin V.card) => y (V.equivFin.symm k) t
  let dz := fun k : Fin V.card => deriv (y (V.equivFin.symm k)) 0
  have hz : HasDerivAt z dz 0 := hasDerivAt_pi.mpr fun i => (hy _).hasDerivAt
  have hh := ((tensor basis₀).hasFDerivAt (z 0)).comp_hasDerivAt 0 hz
  rw [ContinuousMultilinearMap.linearDeriv_apply] at hh
  have he : ∑ k, tensor basis₀ (Function.update (z 0) k (dz k)) =
      ∑ i : ↥V, frozen (Function.update (fun i => y i 0) i (deriv (y i) 0)) :=
    Fintype.sum_equiv V.equivFin.symm _ _ fun k =>
      (frozen_update (x := fun i => y i 0) k (dz k)).symm
  rw [he] at hh
  exact hh

theorem measured_deriv (hy : ∀ i, DifferentiableAt ℝ (y i) 0) (hR : DifferentiableAt ℝ R 0)
    (χ : Wide) (U : ∀ i : ↥V, Table.Map (Fiber G v r {i.val}))
    (he : ∀ i w, N.eval _ (frozen (Function.update (fun j => y j 0) i (point χ w))) (R 0) =
      Slot.price G χ.val w.val * U i w) :
    HasDerivAt (fun t => N.eval _ (frozen (fun i => y i t)) (R t))
      ((∑ i : ↥V, N.eval _ (deriv (y i) 0) (U i)) +
        N.eval _ (frozen (fun i => y i 0)) (deriv R 0)) 0 := by
  have hh := ((N.eval _).hasFDerivAt.comp_hasDerivAt 0
    (frozen_deriv hy)).clm_apply hR.hasDerivAt
  rw [map_sum,_root_.sum_apply] at hh
  have h := fun i => slot_pair χ (R 0) i (U i) (he i) (deriv (y i) 0)
  rw [sum_congr (s₁ := univ) rfl (fun i _ => h i)] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial
end
