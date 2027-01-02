module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Collect
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Combine any finite collection of graph measures at the common price, including the empty collection with its one genuine vacuum charge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed

open Network Network.Flow
open Spherical Spherical.Projection
open Spherical.Projection.Registration
open Spherical.Mixed (Graph)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested tuple_tested)
open MeasureTheory Function Finset
open scoped Classical

variable {κ I E U Y : Type} [Fintype I] [MeasurableSpace E] [MeasurableSpace U]
    {F : Frame κ} {M : Model F} {s : ℝ}

open Real (exp)
variable (M : Model F) (s : ℝ)

theorem quotient_le (g : I → Graph) : |M.quotient s g| ≤ exp M.loss := by
  cases isEmpty_or_nonempty I
  · have hg := pool_gap g s
    rw [Fintype.sum_empty] at hg
    have hs : Model.extent F (pool g) s ≤ 1 := by
      rw [Model.extent,pool_count,pool_length,Fintype.sum_empty,Fintype.sum_empty]
      simp only [Nat.cast_zero,add_zero]
      exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (gapRate_pos _).le hg)
    rw [Model.quotient,Fintype.prod_empty,div_one,abs_of_pos (M.price_pos _ _),Model.price,
      pool_count,pool_length,Fintype.sum_empty,Fintype.sum_empty,pow_zero,pow_zero,
      one_mul,one_mul]
    exact Real.exp_le_exp.mpr (mul_le_of_le_one_right M.loss_pos.le hs)
  exact (M.quotient_bound s g).trans (Real.one_le_exp_iff.mpr M.loss_pos.le)

def gather (I : Type) [Fintype I] : N (I → Graph) →L[ℝ] N Graph :=
  N.push pool (M.quotient s) measurable_pool (M.measurable_quotient s)
    (Real.exp_pos _).le (quotient_le M s)

def combine (I : Type) [Fintype I] :
    ContinuousMultilinearMap ℝ (fun _ : I => N Graph) (N Graph) :=
  (gather M s I).compContinuousMultilinearMap (Registration.tensor I)

theorem combine_bound : ‖combine M s I‖ ≤ exp M.loss :=
  (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) tensor_bound).trans
      (N.norm_push_le _ _ _ _ _ _))

theorem combine_atom (g : I → Graph) :
    combine M s I (fun i => M.raw s (g i)) = M.raw s (pool g) := by
  change gather M s I (Registration.tensor I (fun i => M.price s (g i) • N.dirac (g i))) = _
  rw [(Registration.tensor I).map_smul_univ (fun i => M.price s (g i)) (fun i => N.dirac (g i)),
    map_smul,tensor_dirac,gather,N.push_dirac,smul_smul,Model.quotient,
    mul_div_cancel₀ _ (prod_pos (fun _ _ => M.price_pos _ _)).ne']
  rfl

def joint (T : Table.Map Graph) (x : I → N Graph) := N.eval _ (combine M s I x) T

theorem joint_tested [DecidableEq I] (T : Table.Map Graph) (x : I → N Graph) (i : I) :
    Tested (fun y => joint M s T (update x i y)) := by
  let e := Fintype.equivFin I
  let V := N.pull pool (M.quotient (J := I) s) measurable_pool (M.measurable_quotient s)
    (Real.exp_pos _).le (quotient_le M s) T
  obtain ⟨j,rfl⟩ := e.symm.surjective i
  obtain ⟨P,hP⟩ := tuple_tested (x ∘ e.symm) j (N.pre Registration.reorder
    Registration.measurable_reorder V)
  refine ⟨P,fun y => ?_⟩
  change N.eval _ (N.tuple (update x (e.symm j) y ∘ e.symm))
    (N.pre Registration.reorder Registration.measurable_reorder V) = _
  rw [update_comp_eq_of_injective x e.symm.injective]
  exact hP y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed
end
