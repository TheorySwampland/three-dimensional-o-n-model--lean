module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Label.Plane.Array
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Code.Discard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Code.Chain

/-! # Exact channel identities for the finite ring table -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Label.Plane

open Filter Matrix MeasureTheory UniqueCFT.Entropy
open scoped Topology

local notation "Pattern" => UniqueCFT.Entropy.Pattern

section Matrix

variable {α : Type*} [DecidableEq α] (μ : ProbabilityMeasure (α → Bool))
    {s t S T : Finset α}

def state (D : Finset α) (hs : s ⊆ S) (ht : t ⊆ T) (hd : Disjoint S T) :
    Matrix (Row s t S T) (Row s t S T) ℝ :=
  (array μ D hs ht hd).map Real.sqrt * ((array μ D hs ht hd).map Real.sqrt)ᵀ

theorem state_reindex (D : Finset α) (hs : s ⊆ S) (ht : t ⊆ T) (hd : Disjoint S T) :
    state μ D hs ht hd = Matrix.reindex (rings hs ht) (rings hs ht) (Mutual.finiteJoint μ D hd) := by
  rw [state, sqrt_array, Loop.Time.Light.Wave.joint_eq_array, Matrix.reindex_apply]
  exact (Matrix.submatrix_mul_equiv _ _ _ (Equiv.refl _) _).symm

theorem tendsto_joint (hd : Disjoint S T) :
    Tendsto (fun D : Finset α => Mutual.finiteJoint μ D hd) atTop (𝓝 (Mutual.localJoint μ hd)) := by
  refine tendsto_pi_nhds.mpr fun x => tendsto_pi_nhds.mpr fun y => ?_
  exact tendsto_reduction_apply μ ((split hd rfl).symm x) ((split hd rfl).symm y)

theorem tendsto_state {ι : Type*} {l : Filter ι} {D : ι → Finset α} (hD : Tendsto D l atTop)
    (hs : s ⊆ S) (ht : t ⊆ T) (hd : Disjoint S T) :
    Tendsto (fun i => state μ (D i) hs ht hd) l
      (𝓝 (Matrix.reindex (rings hs ht) (rings hs ht) (Mutual.localJoint μ hd))) := by
  refine tendsto_pi_nhds.mpr fun x => tendsto_pi_nhds.mpr fun y => ?_
  simp only [state_reindex, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact ((tendsto_reduction_apply μ
    ((split hd rfl).symm ((rings hs ht).symm x))
    ((split hd rfl).symm ((rings hs ht).symm y))).comp hD)

end Matrix

variable {α : Type} [DecidableEq α] (μ : ProbabilityMeasure (α → Bool))
    {s t S T : Finset α}

theorem state_channel (D : Finset α) (hs : s ⊆ S) (ht : t ⊆ T) (hd : Disjoint S T) :
    state μ D hs ht hd =
      ((Channel.ofEquiv (Mutual.subsetSplit hs)).tensor
        (Channel.ofEquiv (Mutual.subsetSplit ht))).map (Mutual.finiteJoint μ D hd) := by
  rw [Channel.map_tensor_equiv, state_reindex]
  rfl

theorem discard_state (D : Finset α) (hs : s ⊆ S) (ht : t ⊆ T) (hd : Disjoint S T)
    (hD : S ∪ T ⊆ D) :
    ((Channel.discardRecord (Pattern s) (Pattern (S \ s))).tensor
      (Channel.discardRecord (Pattern t) (Pattern (T \ t)))).map (state μ D hs ht hd) =
      Mutual.finiteJoint μ D (hd.mono hs ht) := by
  rw [state_reindex, ← Mutual.restrictBoth_finiteJoint μ hd hs ht hD]
  ext x y
  rw [Channel.discard_pair, Mutual.restrictBoth_apply, Fintype.sum_prod_type]
  rfl

theorem tendsto_discard {ι : Type*} {l : Filter ι} {D : ι → Finset α} (hD : Tendsto D l atTop)
    (hs : s ⊆ S) (ht : t ⊆ T) (hd : Disjoint S T) :
    Tendsto (fun i => ((Channel.discardRecord (Pattern s) (Pattern (S \ s))).tensor
      (Channel.discardRecord (Pattern t) (Pattern (T \ t)))).map (state μ (D i) hs ht hd)) l
      (𝓝 (Mutual.localJoint μ (hd.mono hs ht))) := by
  refine ((tendsto_joint μ (hd.mono hs ht)).comp hD).congr' ?_
  filter_upwards [hD.eventually (eventually_ge_atTop (S ∪ T))] with i hi
  exact (discard_state μ (D i) hs ht hd hi).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Label.Plane
end
