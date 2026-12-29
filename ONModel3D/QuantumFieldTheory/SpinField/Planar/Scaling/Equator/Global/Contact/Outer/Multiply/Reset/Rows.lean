module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Reset.Sites.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Rows.Sandwich

/-! The paired reset and its diagonal factor give bounded row tables.
Their matrix factorization passes to the full Hilbert ultraproduct. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Rows

open Filter Matrix MeasureTheory UniqueCFT.Entropy Loop.Time.Light
open Plane.Bridge (Config)
open scoped Matrix.Norms.L2Operator

variable (ν : ProbabilityMeasure Config) {A B P Q R : Sites}
    (ha : ∀ i, A i ⊆ P i) (hb : ∀ i, B i ⊆ Q i) (hd : ∀ i, Disjoint (P i) (Q i))
    (hR : ∀ i, P i ∪ Q i ⊆ R i) (k : ℕ → ℕ)
    {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (a : ∀ i, Entry.Head (A i) (P i) (k i) → I) (b : ∀ i, Entry.Head (B i) (Q i) (k i) → J)
    {r : ℝ}

private theorem norm_siteScale_le (hr : 0 < r) (i : ℕ) (w : UniqueCFT.Entropy.Pattern (Plane.block (k i) (R i))) :
    ‖Reset.siteScale ν (ha i) (hb i) (hd i) (hR i) (k i) (a i) (b i) r w‖ ≤ 1 / r := by
  let p := Reset.siteTable ν (ha i) (hb i) (hd i) (R i) (k i)
  let c := Reset.jointCoordinates (ha i) (hb i) (hd i) (hR i) (k i) w
  let s := Reset.labelProbability p (a i) (b i) c.2.1.1 c.2.1.2 c.2.2
  have hp : ∀ w z, 0 ≤ p w z := Label.Plane.array_nonneg (Plane.data ν) _ _ _ _
  have hs (x : I) (y : J) : 0 ≤ s x y := Reset.labelProbability_nonneg hp _ _ _ _ _ _ _
  have hS (x : I) (y : J) : s x y ≤ 1 := by
    refine (Finset.single_le_sum (fun j _ => hs x j) (Finset.mem_univ y)).trans ?_
    refine (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => hs i j)
      (Finset.mem_univ x)).trans ?_
    exact Reset.labelProbability_total (p := p) (a i) (b i) c.2.1.1 c.2.1.2 c.2.2
  let α := Reset.labelMass (Label.left p) (a i) c.2.1.1 (a i (c.1.1,c.2.1.1))
  let β := Reset.labelMass (Label.right p) (b i) c.2.1.2 (b i (c.1.2,c.2.1.2))
  have hα : 0 ≤ α := Reset.labelMass_nonneg (Label.left_nonneg hp) _ _ _
  have hβ : 0 ≤ β := Reset.labelMass_nonneg (Label.right_nonneg hp) _ _ _
  let N := Real.sqrt (s (a i (c.1.1,c.2.1.1)) (b i (c.1.2,c.2.1.2)))
  have hN : N ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (hS _ _)
  change ‖((N / Real.sqrt (α+r) / Real.sqrt (β+r) : ℝ) : ℂ)‖ ≤ _
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  rw [div_div]
  refine (div_le_div_of_nonneg_right hN (by positivity)).trans ?_
  apply div_le_div_of_nonneg_left zero_le_one hr
  calc
    r = Real.sqrt r * Real.sqrt r := (Real.mul_self_sqrt hr.le).symm
    _ ≤ Real.sqrt (α+r) * Real.sqrt (β+r) :=
      mul_le_mul (Real.sqrt_le_sqrt (le_add_of_nonneg_left hα))
        (Real.sqrt_le_sqrt (le_add_of_nonneg_left hβ)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

def scaleTable (hr : 0 < r) : Table (low R k) where
  matrix p := diagonal (Reset.siteScale ν (ha p.1) (hb p.1) (hd p.1) (hR p.1) (k p.1) (a p.1) (b p.1) r)
  bounded := ⟨1/r,fun p => by
    rw [l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr (norm_siteScale_le ν ha hb hd hR k a b hr p.1)⟩

def pairedTable (hr : 0 < r) : Table (low R k) where
  matrix p := Reset.pairedAt ν (ha p.1) (hb p.1) (hd p.1) (hR p.1) (k p.1) (a p.1) (b p.1) r
  bounded := ⟨1,fun p => Reset.pairedAt_norm ν (ha p.1) (hb p.1) (hd p.1) (hR p.1) (k p.1) (a p.1) (b p.1) r hr⟩

variable {U : Ultrafilter ℕ} {V : Ultrafilter Index}

theorem norm_scaleTable_read (hr : 0 < r) : ‖(scaleTable ν ha hb hd hR k a b hr).read V‖ ≤ 1/r :=
  Table.norm_read _ V (by positivity) (.of_forall fun p => by
    change ‖diagonal _‖ ≤ _
    rw [l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr (norm_siteScale_le ν ha hb hd hR k a b hr p.1))

theorem norm_pairedTable_read (hr : 0 < r) : ‖(pairedTable ν ha hb hd hR k a b hr).read V‖ ≤ 1 :=
  Table.norm_read _ V zero_le_one (.of_forall fun p =>
    Reset.pairedAt_norm ν (ha p.1) (hb p.1) (hd p.1) (hR p.1) (k p.1) (a p.1) (b p.1) r hr)

theorem pairedTable_selfAdjoint (hr : 0 < r) (hV : (V : Filter Index) ≤ mesh U) :
    IsSelfAdjoint ((pairedTable ν ha hb hd hR k a b hr).read V) :=
  Table.selfAdjoint _ ((fit hV R k).mono fun p hp =>
    ⟨(low_bits hp.1).trans hp.2,Reset.pairedAt_star ν (ha p.1) (hb p.1) (hd p.1) (hR p.1) (k p.1) (a p.1) (b p.1) r⟩)

set_option maxHeartbeats 400000 in
theorem pairedTable_factor (hr : 0 < r) (hV : (V : Filter Index) ≤ mesh U) :
    (pairedTable ν ha hb hd hR k a b hr).read V =
      (scaleTable ν ha hb hd hR k a b hr).read V *
        ((referenceTable ν ha k).read V * (referenceTable ν hb k).read V) *
      (scaleTable ν ha hb hd hR k a b hr).read V := by
  let S := scaleTable ν ha hb hd hR k a b hr
  let X := referenceTable ν ha k
  let Y := referenceTable ν hb k
  let T := pairedTable ν ha hb hd hR k a b hr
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
  let hP : low P k p ⊆ low R k p := Plane.block_mono le_rfl (Finset.subset_union_left.trans (hR p.1))
  let hQ : low Q k p ⊆ low R k p := Plane.block_mono le_rfl (Finset.subset_union_right.trans (hR p.1))
  simp only [Ultra.act_apply,T.family_apply hp,S.family_apply hp,X.family_apply (hP.trans hp),
    Y.family_apply (hQ.trans hp)]
  have hT : T.matrix p = S.matrix p * (Reset.siteExpand hP (X.matrix p) *
      Reset.siteExpand hQ (Y.matrix p)) * S.matrix p :=
    Reset.pairedAt_factor ν (ha p.1) (hb p.1) (hd p.1) (hR p.1) (k p.1) (a p.1) (b p.1) r
  rw [hT,← Edge.regionHom_apply,map_mul,map_mul,map_mul]
  simp only [Edge.regionHom_apply]
  rw [show Wave.onRegion hp (Reset.siteExpand hP (X.matrix p)) =
    Wave.onRegion (hP.trans hp) (X.matrix p) from Edge.onRegion_trans hP hp _,
    show Wave.onRegion hp (Reset.siteExpand hQ (Y.matrix p)) =
    Wave.onRegion (hQ.trans hp) (Y.matrix p) from Edge.onRegion_trans hQ hp _]; rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Rows
end
