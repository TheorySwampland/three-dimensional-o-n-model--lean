module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed.Piece
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Support

/-! The exact location of a spherical graph is a measurable property of the registered state. Restricting and erasing it recovers a measure carried by the declared cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed

open Network Network.Flow
open Filter MeasureTheory Finset
open Letter.Period.Magnetic (N)
open Spherical Spherical.Projection
open Spherical.Atlas (Cell)
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Spherical.Pressure.Convolution.Raw.Surface (erase)
open Shield.Frontier.Letter
open Shield.Frontier.Letter.Activation.Record.Arc
open scoped Classical Topology
variable {κ : Type} {F : Frame κ} {M : Model F} {n : ℕ}
    {a θ : Wide} {B α : ℝ}
local notation "Y" => Cell n
local notation "W" => Surface.State (Cell n) Unit M n
local notation "L₀" => Kernel (Cell n) Unit M n
local notation "σ" => 1/(n:ℝ)
local notation "used" => (fun w : W => Finset.card (Activation.Label.seen (Prod.fst w)))

open Pressure.Convolution (Carried)

theorem measurable_located : MeasurableSet {w : W | Located w} := by
  have hh : {w : W | Located w} = ⋃ A : Finset Y,
      {w : W | w.1.seen = A} ∩ {w : W | M.Valid Cell.center σ A w.2.val} := by
    ext w
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_inter_iff,Located]
    exact ⟨fun h => ⟨_,rfl,h⟩,by rintro ⟨A,rfl,h⟩; exact h⟩
  rw [hh]
  exact MeasurableSet.iUnion fun A => (seen_measurable A).inter
    ((M.measurable_valid Cell.center σ A).preimage (measurable_subtypeVal.comp measurable_snd))

def Placed (μ : N W) : Prop :=
  ∀ f : Table.Map W, (∀ w, Located w → f w = 0) → N.eval _ μ f = 0

namespace Placed
variable {μ : N (Surface.State (Cell n) Unit M n)}

theorem lower (hμ : Placed μ) (a θ : Wide) : Placed (Global.lower a θ μ) := by
  intro f hf
  rw [Global.lower,N.eval_push]
  exact hμ _ fun w hw => by rw [N.pull_apply,id_eq,hf w hw,mul_zero]

theorem gate (hμ : Placed μ) (A : Finset Y) : Placed (Global.gate A μ) := by
  intro f hf
  rw [Global.gate,N.eval_push]
  exact hμ _ fun w hw => by rw [N.pull_apply,id_eq,hf w hw,mul_zero]

theorem strip (hμ : Placed μ) (ha : M.loss ≤ a.val) (A : Finset Y) :
    Carried (M.Valid Cell.center σ A) (Seed.strip ha A μ) := by
  intro f hf
  rw [Seed.strip,ContinuousLinearMap.comp_apply,Pressure.Convolution.Raw.Surface.erase,N.eval_push,slice,N.eval_push]
  refine hμ _ fun w hw => ?_
  rw [N.pull_apply,id_eq,N.pull_apply]
  split
  · next h => rw [← h] at hf; rw [hf _ hw,mul_zero,mul_zero]
  rw [zero_mul]

theorem sum {ι : Type} (s : Finset ι) {v : ι → N W} (h : ∀ i ∈ s, Placed (v i)) :
    Placed (∑ i ∈ s, v i) := by
  intro f hf
  rw [map_sum,_root_.sum_apply]
  exact sum_eq_zero fun i hi => h i hi _ hf

theorem tsum {v : ℕ → N W} (h : ∀ i, Placed (v i)) : Placed (∑' i, v i) := by
  intro f hf
  by_cases hv : Summable v
  · let P := (ContinuousLinearMap.apply ℝ ℝ f).comp (N.eval W)
    change P _ = _
    rw [P.map_tsum hv]
    have hh : (fun i => P (v i)) = (fun _ : ℕ => (0:ℝ)) := funext fun i => h i f hf
    rw [hh,tsum_zero]
  rw [tsum_eq_zero_of_not_summable hv,map_zero,_root_.zero_apply]

end Placed

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed
end
