module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Report.Analytic

/-! Stability of the entire product price on one finite word table.
The continuity argument is uniform in the variation of the root slot,
which is charged separately after the radius has been fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Near

open Finset Network Network.Flow Filter
open Network.Flow.Slot (Mass)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Packing (Grid chargeSet)
open Letter.Period.Magnetic.Report
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Precision.Activity (size)
open scoped Classical Topology

variable {A Θ κ : Type} [Fintype A] [Fintype Θ] {m : ℕ}
    {Δ D M u σ α : ℝ} {F : Frame κ} (S : Step F u Δ σ m A Θ)

local notation "E" => Mass F u
local notation "Z" => Table.Map F.Tone × (A → E)
local notation "Sites" => Active m S.r

def leg (z : Z) (s : Sites) (j : Fin s.val.card → Mode A) (i : Fin s.val.card) :=
  ‖S.combined z.1 z.2 (S.depth s j i) (j i)‖ *
    (tile F m (S.depth s j i)).val^(-Placement.loss F S.η.val)

def weight (θ : Θ) (s : Sites) (j : Fin s.val.card → Mode A) :=
  ∏ i, ‖S.weights.z θ (site s.val i) (j i)‖

def factor (θ : Θ) (s : Sites) (j : Fin s.val.card → Mode A) (k : Fin s.val.card)
    (z : Z) := weight S θ s j * ∏ i ∈ univ.erase k, leg S z s j i

theorem continuous_prod (s : Sites) (j : Fin s.val.card → Mode A) (U : A → E)
    (c : Finset (Fin s.val.card)) :
    ContinuousAt (fun z => ∏ i ∈ c, leg S z s j i) (S.op.base,U) := by
  have ht (i : Fin s.val.card) : ContinuousAt (fun z => leg S z s j i) (S.op.base,U) := by
    refine ContinuousAt.mul (ContinuousAt.norm ?_) continuousAt_const
    have hx := (ContinuousLinearMap.fst ℝ (Table.Map F.Tone) (A → E)).analyticAt (S.op.base,U)
    have hy := (ContinuousLinearMap.snd ℝ (Table.Map F.Tone) (A → E)).analyticAt (S.op.base,U)
    have ha := analytic_apply ((S.op.analytic_scalar S.mark).comp_of_eq hx rfl) hy
    unfold Step.combined
    refine AnalyticAt.continuousAt (𝕜 := ℝ) (Finset.analyticAt_fun_sum _ fun b _ => ?_)
    exact analytic_apply ((S.op.analytic_part S.mark _ _ _).comp_of_eq hx rfl) (ha.prod hy)
  have hg (t : Finset (Fin s.val.card)) : ContinuousAt
      (fun z => ∏ i ∈ t, leg S z s j i) (S.op.base,U) := by
    induction t using Finset.induction_on with
    | empty => simp only [prod_empty]; exact continuousAt_const
    | @insert i t hi ih =>
      simp only [prod_insert hi]
      exact (ht i).mul ih
  exact hg c

theorem continuous_factor (θ : Θ) (s : Sites) (j : Fin s.val.card → Mode A)
    (k : Fin s.val.card) (U : A → E) :
    ContinuousAt (factor S θ s j k) (S.op.base,U) := by
  exact continuousAt_const.mul (continuous_prod S s j U _)

theorem envelope (U : A → E) (K : ℝ) :
    ∀ᶠ B : ℝ in atTop, ∀ᶠ z in 𝓝 (S.op.base,U),
      ∀ (s : Sites) j (c : Finset (Fin s.val.card)),
        K^c.card * ∏ i ∈ c, leg S z s j i ≤ B := by
  simp only [Filter.eventually_all]
  intro s j c
  let f (z : Z) := K^c.card * ∏ i ∈ c, leg S z s j i
  have hc : ContinuousAt f (S.op.base,U) :=
    continuousAt_const.mul (continuous_prod S s j U c)
  filter_upwards [eventually_gt_atTop (f (S.op.base,U))] with B hB
  exact hc.tendsto.eventually (ge_mem_nhds hB)

theorem slack (U : A → E) (D M α : ℝ) :
    ∀ᶠ z in 𝓝 (S.op.base,U), ∀ θ s j k,
      (factor S θ s j k z - factor S θ s j k (S.op.base,U)) * max 1 ‖S.mark‖ ≤
        (width m:ℝ)^Δ * chargeSet (price S D M α) α s.val := by
  simp only [Filter.eventually_all]
  intro θ s j k
  have hc := ((continuous_factor S θ s j k U).sub
    (continuousAt_const (y := factor S θ s j k (S.op.base,U)))).mul
    (continuousAt_const (y := max 1 ‖S.mark‖))
  refine hc.tendsto.eventually (ge_mem_nhds ?_)
  change (factor S θ s j k (S.op.base,U) - factor S θ s j k (S.op.base,U)) * max 1 ‖S.mark‖ < _
  rw [sub_self,zero_mul]
  exact mul_pos (Real.rpow_pos_of_pos (mesh_pos m) _) (chargeSet_pos (price_pos S D M α) s.val)

variable {U : A → Mass F u}

theorem product (h : S.Estimate D α) (hM : 0 < M) (hΔ : Δ ≤ 3)
    (hu : ‖(S.scalar S.op.base U,U)‖ ≤ M) :
    ∀ᶠ z in 𝓝 (S.op.base,U), ∀ θ s j k (v : A → E),
      weight S θ s j * (‖input S.mark (j k) v‖ * ∏ i ∈ univ.erase k, leg S z s j i) ≤
        (2*(width m:ℝ)^Δ * size v) * chargeSet (price S D M α) α s.val := by
  filter_upwards [slack S U D M α] with z hz θ s j k v
  let g := (width m:ℝ)^Δ * chargeSet (price S D M α) α s.val
  let C := max 1 ‖S.mark‖
  have hc : 0 < C := lt_max_of_lt_left one_pos
  have hg : 0 < g := mul_pos (Real.rpow_pos_of_pos (mesh_pos m) _)
    (chargeSet_pos (price_pos S D M α) s.val)
  have ho : factor S θ s j k (S.op.base,U) * ‖input S.mark (j k) v‖ ≤ g * size v := by
    rw [factor,mul_right_comm,mul_assoc]
    unfold g
    rw [mul_right_comm ((width m:ℝ)^Δ)]
    exact product_price h hM hΔ θ s j k U v hu
  have he := (le_div_iff₀ hc).mpr (hz θ s j k)
  have hb := (mul_le_mul_of_nonneg_right he (norm_nonneg (input S.mark (j k) v))).trans
    (mul_le_mul_of_nonneg_left (input_le S.mark (j k) v) (div_pos hg hc).le)
  rw [← mul_assoc,div_mul_cancel₀ _ hc.ne'] at hb
  have hm := add_le_add hb ho
  rw [← add_mul,sub_add_cancel] at hm
  rw [← mul_assoc,mul_right_comm]
  exact hm.trans_eq (by unfold g; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Near
end
