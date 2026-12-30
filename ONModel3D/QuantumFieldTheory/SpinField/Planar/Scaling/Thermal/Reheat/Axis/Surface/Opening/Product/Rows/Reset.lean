module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Rows.Sandwich
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Reset.Rows
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Reset.Rows

/-! Factor the paired reset through the two thermal reference operators.
The paired and reference operators are self-adjoint contractions. -/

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
open scoped Topology

variable (β : ℕ → Band) {A B P Q R : Sites}
    (ha : ∀ i, A i ⊆ P i) (hb : ∀ i, B i ⊆ Q i) (hd : ∀ i, Disjoint (P i) (Q i))
    (hR : ∀ i, P i ∪ Q i ⊆ R i) (k : ℕ → ℕ)
    {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (a : ∀ i, Entry.Head (A i) (P i) (k i) → I) (b : ∀ i, Entry.Head (B i) (Q i) (k i) → J)
    {r : ℝ}

def scaleTable (hr : 0 < r) : Table (low R k) where
  matrix p := diagonal (Reset.siteScale (XY.freeState (β p.1)) (ha p.1) (hb p.1) (hd p.1) (hR p.1) (k p.1) (a p.1) (b p.1) r)
  bounded := ⟨1/r,fun p => by
    rw [l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr (norm_siteScale_le (XY.freeState (β p.1)) ha hb hd hR k a b hr p.1)⟩

def pairedTable (hr : 0 < r) : Table (low R k) where
  matrix p := Reset.pairedAt (XY.freeState (β p.1)) (ha p.1) (hb p.1) (hd p.1) (hR p.1) (k p.1) (a p.1) (b p.1) r
  bounded := ⟨1,fun p => Reset.pairedAt_norm (XY.freeState (β p.1)) (ha p.1) (hb p.1) (hd p.1) (hR p.1) (k p.1) (a p.1) (b p.1) r hr⟩

variable {U : Ultrafilter ℕ} {V : Ultrafilter Index}

theorem norm_scaleTable_read (hr : 0 < r) : ‖(scaleTable β ha hb hd hR k a b hr).read V‖ ≤ 1/r :=
  Table.norm_read _ V (by positivity) (.of_forall fun p => by
    change ‖diagonal _‖ ≤ _
    rw [l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr (norm_siteScale_le (XY.freeState (β p.1)) ha hb hd hR k a b hr p.1))

theorem norm_pairedTable_read (hr : 0 < r) : ‖(pairedTable β ha hb hd hR k a b hr).read V‖ ≤ 1 :=
  Table.norm_read _ V zero_le_one (.of_forall fun p =>
    Reset.pairedAt_norm (XY.freeState (β p.1)) (ha p.1) (hb p.1) (hd p.1) (hR p.1) (k p.1) (a p.1) (b p.1) r hr)

theorem pairedTable_selfAdjoint (hr : 0 < r) (hV : (V : Filter Index) ≤ mesh U) :
    IsSelfAdjoint ((pairedTable β ha hb hd hR k a b hr).read V) :=
  Table.selfAdjoint _ ((fit hV R k).mono fun p hp =>
    ⟨(low_bits hp.1).trans hp.2,Reset.pairedAt_star (XY.freeState (β p.1)) (ha p.1) (hb p.1) (hd p.1) (hR p.1) (k p.1) (a p.1) (b p.1) r⟩)

set_option maxHeartbeats 400000 in
theorem pairedTable_factor (hr : 0 < r) (hV : (V : Filter Index) ≤ mesh U) :
    (pairedTable β ha hb hd hR k a b hr).read V =
      (scaleTable β ha hb hd hR k a b hr).read V *
        ((referenceTable β ha k).read V * (referenceTable β hb k).read V) *
      (scaleTable β ha hb hd hR k a b hr).read V := by
  let S := scaleTable β ha hb hd hR k a b hr
  let X := referenceTable β ha k
  let Y := referenceTable β hb k
  let T := pairedTable β ha hb hd hR k a b hr
  have hf : ∀ᶠ p in V, low R k p ⊆ Patch.total p :=
    (fit hV R k).mono fun _ hp => (low_bits hp.1).trans hp.2
  apply Ultra.operator_ext
  intro x
  change Ultra.operator V T.family (Ultra.vector V x) =
    (Ultra.operator V S.family * (Ultra.operator V X.family * Ultra.operator V Y.family) *
      Ultra.operator V S.family) (Ultra.vector V x)
  simp only [mul_apply_eq_comp,Ultra.operator_vector]
  apply Ultra.vector_eq
  filter_upwards [hf] with p hp
  let hP : low P k p ⊆ low R k p := Equator.Plane.block_mono le_rfl (Finset.subset_union_left.trans (hR p.1))
  let hQ : low Q k p ⊆ low R k p := Equator.Plane.block_mono le_rfl (Finset.subset_union_right.trans (hR p.1))
  simp only [Ultra.act_apply,T.family_apply hp,S.family_apply hp,X.family_apply (hP.trans hp),
    Y.family_apply (hQ.trans hp)]
  have hT : T.matrix p = S.matrix p * (Reset.siteExpand hP (X.matrix p) *
      Reset.siteExpand hQ (Y.matrix p)) * S.matrix p :=
    Reset.pairedAt_factor (XY.freeState (β p.1)) (ha p.1) (hb p.1) (hd p.1) (hR p.1) (k p.1) (a p.1) (b p.1) r
  rw [hT,← Edge.regionHom_apply,map_mul,map_mul,map_mul]
  simp only [Edge.regionHom_apply]
  rw [show Wave.onRegion hp (Reset.siteExpand hP (X.matrix p)) =
    Wave.onRegion (hP.trans hp) (X.matrix p) from Edge.onRegion_trans hP hp _,
    show Wave.onRegion hp (Reset.siteExpand hQ (Y.matrix p)) =
    Wave.onRegion (hQ.trans hp) (Y.matrix p) from Edge.onRegion_trans hQ hp _]; rfl

theorem reference_star (hv : (V : Filter Index) ≤ mesh U) (β : ℕ → Band)
    {A P : Sites} (ha : ∀ i, A i ⊆ P i) (k : ℕ → ℕ) :
    IsSelfAdjoint ((referenceTable β ha k).read V) :=
  Table.selfAdjoint _ ((fit hv P k).mono fun p hp =>
    ⟨(low_bits hp.1).trans hp.2,referenceAt_star (XY.freeState (β p.1)) (ha p.1) (k p.1)⟩)

theorem reference_norm (V : Ultrafilter Index) (β : ℕ → Band)
    {A P : Sites} (ha : ∀ i, A i ⊆ P i) (k : ℕ → ℕ) :
    ‖(referenceTable β ha k).read V‖ ≤ 1 :=
  Table.norm_read _ V zero_le_one
    (.of_forall fun p => referenceAt_norm (XY.freeState (β p.1)) (ha p.1) (k p.1))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Rows
end
