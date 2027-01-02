module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Guard.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest.Residue

/-! Each retained gap carries one normalized test. Flattening a forest pack preserves the disjointness of its actual protecting shells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product

open Finset MeasureTheory
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Letter.Packet.Field.Annulus (band)
open Recovery.Strong.Magnetic (info info_le)
open Chain.Scale.Report.Gain.Joining
open Precision.Circuit.Prune
open Real (exp)
open scoped Classical

variable {t : ℝ}

open Network
open Precision.Forest (Pack)

variable {μ : FieldLaw 2} {ht : 100 ≤ t} {η ρ D d a : ℝ}
    {U : Set Volume.Space} {Y : Field 2 → ℝ} {R : Spot → Prop}

def Guard (R : Spot → Prop) (μ : FieldLaw 2) (ht : 100 ≤ t) (η a : ℝ)
    (U : Set Volume.Space) (Y : Field 2 → ℝ) : Prop :=
  ∃ (x : Point 2) (r : Spacing) (X : Field 2 → ℝ),
    R (gapSpot ht x r) ∧ (gapRing x r).shell t ⊆ U ∧
    Measurable[info (band x r.val)] X ∧ (∀ ω, X ω ∈ Set.Icc (0:ℝ) 1) ∧
    (∫ ω, X ω ∂μ.toMeasure) ≤ η/2 ∧ 0 < a ∧ Y = fun ω => X ω / a

theorem pack_guards (h : Pack (Guard R μ ht η a) U Y) :
    ∃ (I : Type) (_ : Fintype I) (x : I → Point 2) (r : I → Spacing) (X : I → Field 2 → ℝ),
      (Set.univ : Set I).PairwiseDisjoint (fun i => (gapRing (x i) (r i)).shell t) ∧
      (∀ i, (gapRing (x i) (r i)).shell t ⊆ U) ∧
      (∀ i, R (gapSpot ht (x i) (r i)) ∧
        Measurable[info (band (x i) (r i).val)] (X i) ∧
        (∀ ω, X i ω ∈ Set.Icc (0:ℝ) 1) ∧ (∫ ω, X i ω ∂μ.toMeasure) ≤ η/2) ∧
      Y = fun ω => ∏ i, (X i ω / a) := by
  induction h with
  | unit u =>
    refine ⟨Empty,inferInstance,Empty.elim,Empty.elim,Empty.elim,?_,
      fun i => i.elim,fun i => i.elim,?_⟩
    · intro i
      exact i.elim
    funext ω
    simp
  | single h =>
    obtain ⟨x,r,X,hr,hu,hm,hb,hl,_,rfl⟩ := h
    refine ⟨Unit,inferInstance,fun _ => x,fun _ => r,fun _ => X,?_,
      fun _ => hu,fun _ => ⟨hr,hm,hb,hl⟩,?_⟩
    · intro i _ j _ hn
      exact (hn (Subsingleton.elim _ _)).elim
    funext ω
    simp
  | enlarge hu _ ih =>
    obtain ⟨I,hI,x,r,X,hp,hv,hx,rfl⟩ := ih
    exact ⟨I,hI,x,r,X,hp,fun i => (hv i).trans hu,hx,rfl⟩
  | join hd _ _ ih ik =>
    obtain ⟨I,hI,x,r,X,hp,hv,hx,rfl⟩ := ih
    obtain ⟨J,hJ,y,s,Z,hq,hw,hy,rfl⟩ := ik
    refine ⟨I ⊕ J,inferInstance,Sum.elim x y,Sum.elim r s,Sum.elim X Z,?_,?_,?_,?_⟩
    · rintro (i|i) _ (j|j) _ hn
      · exact hp (Set.mem_univ i) (Set.mem_univ j) (fun h => hn (congrArg Sum.inl h))
      · exact hd.mono (hv i) (hw j)
      · exact hd.symm.mono (hw i) (hv j)
      exact hq (Set.mem_univ i) (Set.mem_univ j) (fun h => hn (congrArg Sum.inr h))
    · rintro (i|i)
      · exact (hv i).trans Set.subset_union_left
      exact (hw i).trans Set.subset_union_right
    · rintro (i|i)
      · exact hx i
      exact hy i
    funext ω
    rw [Pi.mul_apply,Fintype.prod_sum_type]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
