module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Reset.Rows
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Reset.Rows.Price
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Reset.Sites.Action
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Limit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Rows.High

/-! Exterior price controls the paired reset on the full vacuum vector
through the sampled volume limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Rows

open Filter Matrix MeasureTheory StatisticalMechanics UniqueCFT.Entropy Loop.Time.Light
open NonGaussian (betaChi)
open Plane.Bridge (Config)

set_option maxHeartbeats 400000 in
theorem pairedTable_vacuum {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)
    {U : Ultrafilter ℕ} {V : Ultrafilter Index} (hU : (U : Filter ℕ) ≤ atTop)
    (hV : (V : Filter Index) ≤ mesh U)
    {A B P Q R : Sites} (ha : ∀ i, A i ⊆ P i) (hb : ∀ i, B i ⊆ Q i)
    (hd : ∀ i, Disjoint (P i) (Q i)) (hR : ∀ i, P i ∪ Q i ⊆ R i) {k : ℕ → ℕ}
    {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {a : ∀ i, Entry.Head (A i) (P i) (k i) → I} {b : ∀ i, Entry.Head (B i) (Q i) (k i) → J}
    {r η θ : ℝ} (hr : 0 < r) (h₁ : Price (k := k) ν a η) (h₂ : Price (k := k) ν b θ) :
    let T := referenceTable (A := fun i => A i ∪ B i) ν (fun i => Reset.core_subset (ha i) (hb i) (hR i)) k
    let S := pairedTable ν ha hb hd hR k a b hr
    let Ω := Ultra.vector V Wave.state
    ‖T.read V Ω - S.read V Ω‖ ^ 2 ≤ 4 * (η + θ + r * (Fintype.card I + Fintype.card J)) := by
  let he (i : ℕ) := Reset.core_subset (ha i) (hb i) (hR i)
  let T := referenceTable ν he k
  let S := pairedTable ν ha hb hd hR k a b hr
  let Ω := Ultra.vector V Wave.state
  let bound := 4 * (η + θ + r * (Fintype.card I + Fintype.card J))
  let one : Ultra.operators Wave.Layer := ⟨fun _ => 1,1,fun _ => ContinuousLinearMap.norm_id_le⟩
  let X := one - (T.family - S.family)
  have hf : ∀ᶠ p in V, low R k p ⊆ Patch.total p :=
    (fit hV R k).mono fun _ hp => (low_bits hp.1).trans hp.2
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
  change ‖T.read V Ω - S.read V Ω‖ ^ 2 ≤ bound
  rw [← hlim]
  refine le_of_forall_pos_le_add fun ε hε => le_of_tendsto (residual V X) ?_
  have hprice := (paired_price ha hb hd hR h₁ h₂).filter_mono hU
  have hsamp : ∀ᶠ p in V, ∀ hp : low R k p ⊆ Patch.total p,
      ‖Wave.state.val p - Wave.onRegion hp (1 - (T.matrix p - S.matrix p)) (Wave.state.val p)‖ ^ 2 ≤ bound + ε := by
    apply Filter.Eventually.filter_mono hV
    apply eventually_mesh.mpr
    filter_upwards [hprice] with i hi
    have hs (n m : ℕ) (hD : Plane.block (k i) (R i) ⊆ Plane.block m (Plane.layer n)) :
        ‖vacuumAt ν _ - Wave.onRegion hD
          (1 - (referenceAt ν (he i) (k i) - Reset.pairedAt ν (ha i) (hb i) (hd i) (hR i) (k i) (a i) (b i) r))
          (vacuumAt ν _)‖ ^ 2 ≤ bound := by
      rw [← Edge.regionHom_apply,map_sub,map_one,map_sub,Edge.regionHom_apply,Edge.regionHom_apply]
      simp only [_root_.sub_apply,one_apply_eq_self,sub_sub_cancel]
      refine (Reset.vacuumAt_paired_error ν (ha i) (hb i) (hd i) (hR i) (k i) (a i) (b i) hr hD).trans ?_
      exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add hi.1 hi.2) le_rfl) (by norm_num)
    exact vacuumAt_residual_sampled_le hν
      (1 - (referenceAt ν (he i) (k i) - Reset.pairedAt ν (ha i) (hb i) (hd i) (hR i) (k i) (a i) (b i) r))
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
