module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Reset.Seam.Sites.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Rows.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Rows.Sandwich
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Limit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Rows.High

/-! The seam error remains bounded after taking the sampled volume
limit and reading the references on the full vacuum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Rows

open Filter Matrix MeasureTheory StatisticalMechanics UniqueCFT.Entropy Loop.Time.Light
open NonGaussian (betaChi)
open Plane (block layer)
open Plane.Bridge (Config)
open Plane.Bridge.Bits (table)
open Redraw (flag)
open scoped MeasureTheory

set_option maxHeartbeats 600000 in
theorem seam_vacuum {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)
    {U : Ultrafilter ℕ} {V : Ultrafilter Index} (hU : (U : Filter ℕ) ≤ atTop)
    (hV : (V : Filter Index) ≤ mesh U) {B A P : Sites}
    (hBA : ∀ j, B j ⊆ A j) (hAP : ∀ j, A j ⊆ P j) {k : ℕ → ℕ}
    {I : Type} [Fintype I] [DecidableEq I] {a : ∀ j, Entry.Head (A j) (P j) (k j) → I} {η δ : ℝ}
    (h : Price (k := k) ν a η)
    (hδ : ∀ i, ∀ᶠ j in atTop,
      ∫ σ, ((ν.toMeasure[(fun σ => flag i (a j (Entry.head (A j) (P j) (k j) σ))) |
        table (block (k j) (P j \ B j))]) σ -
        (ν.toMeasure[(fun σ => flag i (a j (Entry.head (A j) (P j) (k j) σ))) |
          table (block (k j) (P j \ A j))]) σ)^2 ∂ν.toMeasure ≤ δ) :
    let T := referenceTable ν (fun j => (hBA j).trans (hAP j)) k
    let S := referenceTable ν hAP k
    let Ω := Ultra.vector V Wave.state
    ‖T.read V Ω - S.read V Ω‖ ^ 2 ≤ 8 * η + 2 * (Fintype.card I : ℝ)^2 * δ := by
  let hb (j : ℕ) := (hBA j).trans (hAP j)
  let T := referenceTable ν hb k
  let S := referenceTable ν hAP k
  let Ω := Ultra.vector V Wave.state
  let C := 8 * η + 2 * (Fintype.card I : ℝ)^2 * δ
  let one : Ultra.operators Wave.Layer := ⟨fun _ => 1,1,fun _ => ContinuousLinearMap.norm_id_le⟩
  let X := one - (T.family - S.family)
  have hf : ∀ᶠ p in V, low P k p ⊆ Patch.total p :=
    (fit hV P k).mono fun _ hp => (low_bits hp.1).trans hp.2
  have hlim : Ω - Ultra.operator V X Ω = T.read V Ω - S.read V Ω := by
    change Ultra.vector V Wave.state - Ultra.operator V X (Ultra.vector V Wave.state) =
      Ultra.operator V T.family (Ultra.vector V Wave.state) - Ultra.operator V S.family (Ultra.vector V Wave.state)
    simp only [Ultra.operator_vector,← map_sub]
    apply Ultra.vector_eq
    filter_upwards with p
    change Wave.state.val p - ((1 : Wave.Layer p →L[ℂ] Wave.Layer p) -
      (T.family.val p - S.family.val p)) (Wave.state.val p) =
      T.family.val p (Wave.state.val p) - S.family.val p (Wave.state.val p)
    simp only [_root_.sub_apply,one_apply_eq_self,sub_sub_cancel]
  change ‖T.read V Ω - S.read V Ω‖ ^ 2 ≤ C
  rw [← hlim]
  refine le_of_forall_pos_le_add fun ε hε => le_of_tendsto (residual V X) ?_
  have hprice := h.exterior.filter_mono hU
  have hδ' := (eventually_all.mpr hδ).filter_mono hU
  have hsamp : ∀ᶠ p in V, ∀ hp : low P k p ⊆ Patch.total p,
      ‖Wave.state.val p - Wave.onRegion hp (1 - (T.matrix p - S.matrix p)) (Wave.state.val p)‖ ^ 2 ≤ C + ε := by
    apply Filter.Eventually.filter_mono hV
    apply eventually_mesh.mpr
    filter_upwards [hprice,hδ'] with j hj hδj
    have hs (n m : ℕ) (hD : block (k j) (P j) ⊆ block m (layer n)) :
        ‖vacuumAt ν _ - Wave.onRegion hD (1 - (referenceAt ν (hb j) (k j) - referenceAt ν (hAP j) (k j)))
          (vacuumAt ν _)‖ ^ 2 ≤ C := by
      rw [← Edge.regionHom_apply,map_sub,map_one,map_sub,Edge.regionHom_apply,Edge.regionHom_apply]
      simp only [_root_.sub_apply,one_apply_eq_self,sub_sub_cancel]
      have he := Reset.Seam.Sites.vacuum_error ν (hBA j) (hAP j) (k j) hD (a j)
      refine he.trans ?_
      rw [Reset.Seam.Sites.tvError_eq_exterior,Reset.Seam.Sites.forecastError_eq]
      have hfe : (∑ i, ∫ σ, ((ν.toMeasure[(fun σ => flag i (a j (Entry.head (A j) (P j) (k j) σ))) |
          table (block (k j) (P j \ B j))]) σ -
          (ν.toMeasure[(fun σ => flag i (a j (Entry.head (A j) (P j) (k j) σ))) |
            table (block (k j) (P j \ A j))]) σ)^2 ∂ν.toMeasure) ≤ (Fintype.card I : ℝ) * δ := by
        simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
          Finset.sum_le_sum (s := Finset.univ) (fun i _ => hδj i)
      have htv := hj (block m (layer n) \ block (k j) (P j)) disjoint_sdiff_self_left
      apply (add_le_add (mul_le_mul_of_nonneg_left htv (by norm_num : (0:ℝ) ≤ 8))
        (mul_le_mul_of_nonneg_left hfe (by positivity))).trans_eq
      dsimp only [C]
      ring
    exact vacuumAt_residual_sampled_le hν
      (1 - (referenceAt ν (hb j) (k j) - referenceAt ν (hAP j) (k j)))
      hε (.of_forall fun n => .of_forall fun m => hs n m)
  filter_upwards [hsamp,hf] with p hp hfit
  have heq : X.val p = Wave.onRegion hfit (1 - (T.matrix p - S.matrix p)) := by
    change 1 - (T.family.val p - S.family.val p) = _
    rw [T.family_apply hfit,S.family_apply hfit,
      ← Edge.regionHom_apply hfit (1 - (T.matrix p - S.matrix p)),map_sub,map_one,map_sub,
      Edge.regionHom_apply,Edge.regionHom_apply]
  rw [heq]
  exact hp hfit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Rows
end
