module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Last.Mass
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The norm estimate for each nonempty terminal family follows by
complexifying the actual collection of graph measures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Last

open Finset Reference Translation.Vacuum Atlas Pressure.Geometry
open Acceleration.Scalar (Hull embed test test_embed test_norm)
open Network Network.Flow
open Spherical.Projection.Registration (Model complexify)
open Letter.Period.Magnetic (N)
open Mixed (Graph)
open scoped Classical

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A} {κ E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Frame κ} {M : Model F}
    {k : ℕ} {p B R C L : ℝ}

local notation "W₀" => Spherical.Projection.Carrier.Common E
local notation "V₀" => Body n ha (Spherical.Projection.Carrier.Common E)
local notation "ρ" => (1/(n:ℝ))

set_option maxHeartbeats 510000
set_option synthInstance.maxHeartbeats 140000
variable (M) (T : Table.Map Graph) (ha) (hb : 0 < b) (k)
local notation "Q₀" => (family (M := M) (ha := ha) (E := E) (b := b) (p := p) (k := k))
local notation "Q₁" => (coefficient (M := M) (ha := ha) (E := E) (b := b) (p := p) (k := k))
variable (hp : 0 ≤ p)
    (t : Finset (Finset (Cell n))) [Nonempty ↥t]

private theorem composition {I V W : Type} [Fintype I]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : ContinuousMultilinearMap ℝ (fun _ : I => W) W)
    (hA : ‖A‖ ≤ 1) (f : I → V →L[ℝ] W) (hf : ∀ i, ‖f i‖ ≤ 2) :
    ‖A.compContinuousLinearMap f‖ ≤ 2 ^ Fintype.card I := by
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le A f).trans
    ((mul_le_of_le_one_left (prod_nonneg fun _ _ => norm_nonneg _) hA).trans ?_)
  have h := prod_le_prod₀ (s := (univ : Finset I))
    (fun i _ => norm_nonneg (f i)) (fun i _ => hf i)
  rwa [prod_const,card_univ] at h

include hb hp in
theorem family_bound :
    ‖(Q₀) t‖ ≤ 2^t.card := by
  have h := composition (M.collect ρ ↥t) (M.collect_bound ρ)
    (fun i => send (E := E) ha b p k i.val) (fun _ => send_bound ha hb hp k _)
  rw [Fintype.card_coe] at h
  exact h

include hb hp in
theorem coefficient_bound (hT : ‖T‖ ≤ B) :
    ‖(Q₁) t T‖ ≤ B*4^t.card := by
  unfold coefficient
  refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
    (mul_le_mul ((test_bound T).trans hT) ?_ (norm_nonneg _)
      ((norm_nonneg _).trans hT))
  refine (complexify ((Q₀) t)).choose_spec.1.trans ?_
  rw [Fintype.card_coe]
  refine (mul_le_mul_of_nonneg_left
    (family_bound (M := M) (ha := ha) (E := E) (k := k) hb hp t)
    (by positivity : 0 ≤ (2:ℝ)^t.card)).trans_eq ?_
  rw [← mul_pow,show (2:ℝ)*2 = 4 by norm_num]

theorem coefficient_read (x : V₀) :
    (Q₁) t T (fun _ => embed _ x) =
      (N.eval _ (M.collect ρ ↥t (fun i => send ha b p k i.val x)) T : ℂ) := by
  change test ((N.eval Graph).flip T) ((complexify ((Q₀) t)).choose
    (fun _ => embed _ x)) = _
  rw [(complexify ((Q₀) t)).choose_spec.2 (fun _ => x),test_embed]
  rfl

theorem coefficient_real (hn : 0 < n) (ht : Convolution.Symmetric M ρ T) (x : V₀) :
    (Q₁) t T (fun _ => embed _ x) =
      (Convolution.read M ρ T ht
        (∏ i ∈ t, Reading.unscale M ρ hn b p k i (Record.coordinate i x)) : ℂ) := by
  rw [coefficient_read]
  have he := Convolution.project_collect M ρ (fun i : t => send ha b p k i.val x)
  simp_rw [project_send M hn b p k _ x] at he
  rw [prod_coe_sort t (fun i => Reading.unscale M ρ hn b p k i (Record.coordinate i x))] at he
  rw [← he,Convolution.read_project]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Last
end
