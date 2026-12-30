module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Rows.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Rows.Reset
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Reset.Sites.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Reset.Seam.Sites.Vacuum
import Mathlib.Tactic.Ring

/-! Compare rowwise constant tables on the sampled vacuum by a single
residual estimate. Apply it to the paired reset and the thin seam. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Rows

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Plane.Bridge (Config)
open Length (Band)
open Equator.Contact.Outer Equator.Contact.Outer.Multiply
open Equator.Loop.Time.Light
open UniqueCFT.Entropy
open Matrix
open Equator.Contact.Outer.Multiply.Rows
open Equator.Plane (Bit block layer)
open scoped Matrix.Norms.L2Operator
open Redraw (flag)
open Equator.Plane.Bridge.Bits (table)
open scoped MeasureTheory
open scoped Topology

private theorem distance (β : ℕ → Band) {U : Ultrafilter ℕ} {V : Ultrafilter Index}
    (hV : (V : Filter Index) ≤ mesh U) {R : Sites} {k : ℕ → ℕ} (T S : Table (low R k))
    (hfixed : ∀ p, T.matrix p - S.matrix p =
      T.matrix (p.1,0,0) - S.matrix (p.1,0,0)) {bound : ℝ}
    (h : ∀ᶠ i in U, ∀ n m : ℕ, ∀ hD : block (k i) (R i) ⊆ block m (layer n),
      let Ω := vacuumAt (XY.freeState (β i)) (block m (layer n))
      ‖Wave.onRegion hD (T.matrix (i,0,0)) Ω - Wave.onRegion hD (S.matrix (i,0,0)) Ω‖ ^ 2 ≤ bound) :
    let Ω := Ultra.vector V (Surface.state β)
    ‖T.read V Ω - S.read V Ω‖ ^ 2 ≤ bound := by
  let Ω := Ultra.vector V (Surface.state β)
  let one : Ultra.operators Wave.Layer := ⟨fun _ => 1,1,fun _ => ContinuousLinearMap.norm_id_le⟩
  let X := one - (T.family - S.family)
  have hf : ∀ᶠ p in V, low R k p ⊆ Patch.total p :=
    (fit hV R k).mono fun _ hp => (low_bits hp.1).trans hp.2
  have hlim : Ω - Ultra.operator V X Ω = T.read V Ω - S.read V Ω := by
    change Ultra.vector V (Surface.state β) - Ultra.operator V X (Ultra.vector V (Surface.state β)) =
      Ultra.operator V T.family (Ultra.vector V (Surface.state β)) - Ultra.operator V S.family (Ultra.vector V (Surface.state β))
    simp only [Ultra.operator_vector,← map_sub]
    apply Ultra.vector_eq
    filter_upwards with p
    change (Surface.state β).val p - ((1 : Wave.Layer p →L[ℂ] Wave.Layer p) -
      (T.family.val p - S.family.val p)) ((Surface.state β).val p) =
      T.family.val p ((Surface.state β).val p) - S.family.val p ((Surface.state β).val p)
    simp only [_root_.sub_apply,one_apply_eq_self,sub_sub_cancel]
  change ‖T.read V Ω - S.read V Ω‖ ^ 2 ≤ bound
  rw [← hlim]
  refine le_of_forall_pos_le_add fun ε hε => le_of_tendsto (residual β V X) ?_
  have hsamp : ∀ᶠ p in V, ∀ hp : low R k p ⊆ Patch.total p,
      ‖(Surface.state β).val p - Wave.onRegion hp (1 - (T.matrix p - S.matrix p)) ((Surface.state β).val p)‖ ^ 2 ≤ bound + ε := by
    apply Filter.Eventually.filter_mono hV
    apply eventually_mesh.mpr
    filter_upwards [h] with i hi
    have hrow := vacuumAt_residual_sampled_le (β i)
      (1 - (T.matrix (i,0,0) - S.matrix (i,0,0))) (d := bound) hε (by
        refine .of_forall fun n => .of_forall fun m hD => ?_
        rw [← Edge.regionHom_apply,map_sub,map_one,map_sub,Edge.regionHom_apply,Edge.regionHom_apply]
        simp only [_root_.sub_apply,one_apply_eq_self,sub_sub_cancel]
        exact hi n m hD)
    filter_upwards [hrow] with n hn
    filter_upwards [hn] with m hm
    intro hp
    rw [hfixed (i,n,m)]
    exact hm hp
  filter_upwards [hsamp,hf] with p hp hfit
  have heq : X.val p = Wave.onRegion hfit (1 - (T.matrix p - S.matrix p)) := by
    change 1 - (T.family.val p - S.family.val p) = _
    rw [T.family_apply hfit,S.family_apply hfit,
      ← Edge.regionHom_apply hfit (1 - (T.matrix p - S.matrix p)),map_sub,map_one,map_sub,
      Edge.regionHom_apply,Edge.regionHom_apply]
  rw [heq]
  exact hp hfit

set_option maxHeartbeats 400000 in
theorem pairedTable_vacuum (β : ℕ → Band)
    {U : Ultrafilter ℕ} {V : Ultrafilter Index} (hU : (U : Filter ℕ) ≤ atTop)
    (hV : (V : Filter Index) ≤ mesh U)
    {A B P Q R : Sites} (ha : ∀ i, A i ⊆ P i) (hb : ∀ i, B i ⊆ Q i)
    (hd : ∀ i, Disjoint (P i) (Q i)) (hR : ∀ i, P i ∪ Q i ⊆ R i) {k : ℕ → ℕ}
    {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {a : ∀ i, Entry.Head (A i) (P i) (k i) → I} {b : ∀ i, Entry.Head (B i) (Q i) (k i) → J}
    {r η θ : ℝ} (hr : 0 < r) (h₁ : Price (k := k) β a η) (h₂ : Price (k := k) β b θ) :
    let T := referenceTable (A := fun i => A i ∪ B i) β (fun i => Reset.core_subset (ha i) (hb i) (hR i)) k
    let S := pairedTable β ha hb hd hR k a b hr
    let Ω := Ultra.vector V (Surface.state β)
    ‖T.read V Ω - S.read V Ω‖ ^ 2 ≤ 4 * (η + θ + r * (Fintype.card I + Fintype.card J)) := by
  let he (i : ℕ) := Reset.core_subset (ha i) (hb i) (hR i)
  let T := referenceTable β he k
  let S := pairedTable β ha hb hd hR k a b hr
  refine distance β hV T S (fun _ => rfl) ?_
  filter_upwards [(paired_price ha hb hd hR h₁ h₂).filter_mono hU] with i hi
  intro n m hD
  refine (Reset.vacuumAt_paired_error (XY.freeState (β i)) (ha i) (hb i) (hd i) (hR i)
    (k i) (a i) (b i) hr hD).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add hi.1 hi.2) le_rfl) (by norm_num)

set_option maxHeartbeats 600000 in
theorem seam_vacuum (β : ℕ → Band)
    {U : Ultrafilter ℕ} {V : Ultrafilter Index} (hU : (U : Filter ℕ) ≤ atTop)
    (hV : (V : Filter Index) ≤ mesh U) {B A P : Sites}
    (hBA : ∀ j, B j ⊆ A j) (hAP : ∀ j, A j ⊆ P j) {k : ℕ → ℕ}
    {I : Type} [Fintype I] [DecidableEq I] {a : ∀ j, Entry.Head (A j) (P j) (k j) → I} {η δ : ℝ}
    (h : Price (k := k) β a η)
    (hδ : ∀ i, ∀ᶠ j in atTop,
      ∫ σ, (((XY.freeState (β j)).toMeasure[(fun σ => flag i (a j (Entry.head (A j) (P j) (k j) σ))) |
        table (block (k j) (P j \ B j))]) σ -
        ((XY.freeState (β j)).toMeasure[(fun σ => flag i (a j (Entry.head (A j) (P j) (k j) σ))) |
          table (block (k j) (P j \ A j))]) σ)^2 ∂(XY.freeState (β j)).toMeasure ≤ δ) :
    let T := referenceTable β (fun j => (hBA j).trans (hAP j)) k
    let S := referenceTable β hAP k
    let Ω := Ultra.vector V (Surface.state β)
    ‖T.read V Ω - S.read V Ω‖ ^ 2 ≤ 8 * η + 2 * (Fintype.card I : ℝ)^2 * δ := by
  let hb (j : ℕ) := (hBA j).trans (hAP j)
  let T := referenceTable β hb k
  let S := referenceTable β hAP k
  refine distance β hV T S (fun _ => rfl) ?_
  filter_upwards [h.exterior.filter_mono hU,(eventually_all.mpr hδ).filter_mono hU] with j hj hδj
  intro n m hD
  have he := Reset.Seam.Sites.vacuum_error (XY.freeState (β j)) (hBA j) (hAP j) (k j) hD (a j)
  refine he.trans ?_
  rw [Reset.Seam.Sites.tvError_eq_exterior,Reset.Seam.Sites.forecastError_eq]
  have hfe : (∑ i, ∫ σ, (((XY.freeState (β j)).toMeasure[(fun σ => flag i (a j (Entry.head (A j) (P j) (k j) σ))) |
      table (block (k j) (P j \ B j))]) σ -
      ((XY.freeState (β j)).toMeasure[(fun σ => flag i (a j (Entry.head (A j) (P j) (k j) σ))) |
        table (block (k j) (P j \ A j))]) σ)^2 ∂(XY.freeState (β j)).toMeasure) ≤ (Fintype.card I : ℝ) * δ := by
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => hδj i)
  have htv := hj (block m (layer n) \ block (k j) (P j)) disjoint_sdiff_self_left
  apply (add_le_add (mul_le_mul_of_nonneg_left htv (by norm_num : (0:ℝ) ≤ 8))
    (mul_le_mul_of_nonneg_left hfe (by positivity))).trans_eq
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Rows
end
