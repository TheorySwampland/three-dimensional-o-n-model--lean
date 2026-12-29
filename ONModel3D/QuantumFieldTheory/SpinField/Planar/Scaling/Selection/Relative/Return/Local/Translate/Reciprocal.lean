module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Translate.Fill

/-! The reciprocal of a finite channel word cancels its likelihood,
including when tested against any disjoint output word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local

open Reference MeasureTheory Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open LocalTest (regular atLetter flag condition_expand cut_ae reverse undoLetter Strong
  cut cut_one cut_inner cut_commute indicator reciprocal transfer insert_cut insert_pull adjoin)
open scoped Classical RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

omit [Fintype A] [Nonempty A] in
private theorem empty_cut (x : ↥(∅ : Finset Site) → A) (f : Hilbert q) :
    cut ∅ x f = f := by
  apply Lp.ext
  filter_upwards [cut_ae ∅ x f] with σ hσ
  rw [hσ,ite_eq_left (Subsingleton.elim _ _)]

omit [Nonempty A] in
private theorem empty_pull (x : ↥(∅ : Finset Site) → A) (f : Hilbert q) :
    (indicator q).pull K ∅ x f = f := by
  have hm (y : ↥(K.support ∅) → A) : (K.block ∅ y).mass x = 1 := by
    change (∏ i : ↥(∅ : Finset Site), (K.rule (y ∘ K.address i)).mass (x i)) = 1
    simp
  simp only [Action.Mask.pull,LinearMap.sum_apply,hm,one_smul]
  exact (indicator q).total (K.support ∅) f

omit [Nonempty A] in
private theorem union_transfer {B U : Finset Site} (h : Disjoint B U)
    (x : ↥B → A) (y : ↥U → A) :
    ∃ z : ↥(B ∪ U) → A,
      (∀ f : Hilbert q, cut (B ∪ U) z f = cut U y (cut B x f)) ∧
      (∀ f : Hilbert q, (indicator q).pull K (B ∪ U) z f =
        (indicator q).pull K U y ((indicator q).pull K B x f)) := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    rw [empty_union]
    exact ⟨y,fun f => by rw [empty_cut],fun f => by rw [empty_pull]⟩
  | @insert i B hi ih =>
    have hui : i ∉ U := fun hu => Finset.disjoint_left.mp h (mem_insert_self i B) hu
    have hBU : Disjoint B U := h.mono_left (subset_insert _ _)
    have hiBU : i ∉ B ∪ U := notMem_union.mpr ⟨hi,hui⟩
    let v : ↥({i} : Finset Site) → A := fun _ => x ⟨i,mem_insert_self i B⟩
    let w : ↥B → A := fun j => x ⟨j.val,mem_insert_of_mem j.property⟩
    have hx : x = adjoin i B v w := by
      funext j
      by_cases hj : j.val = i
      · have he : j = ⟨i,mem_insert_self i B⟩ := Subtype.ext hj
        rw [he]
        simp [adjoin,v]
      · simp [adjoin,hj,w]
    obtain ⟨z,hcz,hpz⟩ := ih hBU w
    rw [hx]
    rw [insert_union]
    refine ⟨adjoin i (B ∪ U) v z, ?_, ?_⟩
    · intro f
      rw [insert_cut hiBU,hcz,insert_cut hi]
    · intro f
      rw [insert_pull K hiBU,hpz,insert_pull K hi]

theorem reciprocal_pair (hk : K.push q = q) {B U : Finset Site} (h : Disjoint B U)
    (x : ↥B → A) (y : ↥U → A) :
    ⟪(Hilbert.tests q).word U y, cut B x (step hk (reciprocal K q B x))⟫ =
      ⟪(Hilbert.tests q).word U y, (Hilbert.tests q).one⟫ := by
  obtain ⟨z,hcz,hpz⟩ := union_transfer (q := q) (K := K) h x y
  rw [← cut_inner,← cut_one U y,cut_commute,← hcz,cut_one,
    transfer hk,hpz,LocalTest.cancel,← transfer hk,constant hk,cut_one]

def reciprocalTest (e : Estimates hk) (B : Finset Site) (x : ↥B → A) : regular hk :=
  tableTest e (K.support B) fun y => ((K.block B y).mass x)⁻¹

theorem reciprocalTest_val (e : Estimates hk) (B : Finset Site) (x : ↥B → A) :
    (reciprocalTest e B x).val = reciprocal K q B x := tableTest_val e _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local
end
