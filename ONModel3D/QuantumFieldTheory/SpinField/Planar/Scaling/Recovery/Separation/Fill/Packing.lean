module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Fill.Family
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

/-! An increasing sequence of finite cube patches covers an
open region up to volume zero while retaining a prescribed patch. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Fill

open MeasureTheory Metric Set QFTInfra.Foundation

variable {W X : Set (Point 2)}

theorem cubes (hW : IsOpen W) :
    ∃ (t : Set (Point 2)) (r : Point 2 → ℝ), t.Countable ∧
      (∀ x ∈ t, 0 < r x ∧ closedBall x (r x) ⊆ W) ∧
      t.PairwiseDisjoint (fun x => closedBall x (r x)) ∧
      ∀ᵐ x ∂(volume : Measure (Point 2)), x ∈ W → ∃ y ∈ t, x ∈ closedBall y (r y) := by
  let f := fun x => {r : ℝ | closedBall x r ⊆ W}
  have hf : ∀ x ∈ W, ∀ δ > 0, (f x ∩ Ioo 0 δ).Nonempty := by
    intro x hx δ hδ
    obtain ⟨ε,hε,he⟩ := nhds_basis_closedBall.mem_iff.mp (hW.mem_nhds hx)
    obtain ⟨r,hr,h⟩ := exists_between (lt_min hε hδ)
    exact ⟨r,(closedBall_subset_closedBall (lt_min_iff.mp h).1.le).trans he,
      hr,(lt_min_iff.mp h).2⟩
  obtain ⟨t,r,ht,_,hr,hp,hd⟩ :=
    Besicovitch.exists_disjoint_closedBall_covering_ae volume f W hf
      (fun _ => 1) fun _ _ => zero_lt_one
  refine ⟨t,r,ht,fun x hx => ⟨(hr x hx).2.1,(hr x hx).1⟩,hd,?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hp] with x hx hw
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (Classical.byContradiction fun hn => hx ⟨hw,hn⟩)
  exact ⟨y,hy,hxy⟩

theorem packed (hW : IsOpen W) (hX : Patch W X) :
    ∃ D : ℕ → Set (Point 2), Monotone D ∧ (∀ n, Patch W (D n)) ∧
      (∀ n, X ⊆ D n) ∧
      ∀ᵐ x ∂(volume : Measure (Point 2)), x ∈ W → x ∈ ⋃ n, D n := by
  obtain ⟨t,r,ht,hr,hd,hv⟩ := cubes (show IsOpen (W \ closure X) from hW.sdiff isClosed_closure)
  let := ht.to_subtype
  obtain ⟨p,hp⟩ := Countable.exists_injective_nat t
  let J (n : ℕ) := p ⁻¹' Iio n
  let D (n : ℕ) := X ∪ ⋃ y : J n, ball y.val.val (r y.val.val)
  have ha (n : ℕ) : Patch W (D n) := by
    have hf : (J n).Finite := (finite_Iio n).preimage hp.injOn
    let := hf.fintype
    refine append hX (fun y : J n => y.val.val) (fun y => r y.val.val)
      (fun y => (hr _ y.val.property).1) (fun y => (hr _ y.val.property).2) ?_
    intro y z hyz
    exact hd y.val.property z.val.property fun he =>
      hyz (Subtype.ext (Subtype.ext he))

  have hi (n : ℕ) : X ⊆ D n := subset_union_left
  refine ⟨D,?_,ha,hi,?_⟩
  · intro m n hmn
    refine union_subset_union_right _ ?_
    exact iUnion_subset fun y => subset_iUnion_of_subset
      (⟨y.val,lt_of_lt_of_le y.property hmn⟩ : J n) Subset.rfl
  have he := ae_all_iff.mpr fun n => ae_interior (ha n)
  filter_upwards [he,hv] with x hx hv' hw
  by_cases hc : x ∈ closure X
  · exact mem_iUnion.mpr ⟨0,hx 0 (closure_mono (hi 0) hc)⟩
  obtain ⟨y,hy,hxy⟩ := hv' ⟨hw,hc⟩
  let n := p ⟨y,hy⟩ + 1
  have hb : ball y (r y) ⊆ D n :=
    (subset_iUnion (fun z : J n => ball z.val.val (r z.val.val))
      ⟨⟨y,hy⟩,Nat.lt_succ_self _⟩).trans subset_union_right
  refine mem_iUnion.mpr ⟨n,hx n (closure_mono hb ?_)⟩
  rwa [closure_ball _ (hr y hy).1.ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Fill
end
