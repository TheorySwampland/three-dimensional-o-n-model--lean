module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Band

/-! A finite list of positions in the original family and integer levels witnesses any lower bound for the number of distinct bins. This gives Borel measurability even when chains coincide. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade

open MeasureTheory Set
open scoped Classical

variable {m n : ℕ} (B : ℝ)

def witness (x : Fin m → Item) (f : Fin n → Fin m × ℤ) : Prop :=
  (∀ i, level B (x (f i).1).first ≤ (f i).2 ∧ (f i).2 < level B ((x (f i).1).last B)) ∧
  Pairwise fun i j => ((x (f i).1).center,(f i).2) ≠ ((x (f j).1).center,(f j).2)

theorem exists_witness (x : Fin m → Item) :
    n ≤ amount B ⟨m,x⟩ ↔ ∃ f : Fin n → Fin m × ℤ, witness B x f := by
  let s := bins B ⟨m,x⟩
  have he : n ≤ amount B ⟨m,x⟩ ↔ Fintype.card (Fin n) ≤ Fintype.card s := by
    rw [Fintype.card_fin,Fintype.card_coe]
    rfl
  rw [he]
  constructor
  · intro h
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
    choose f hf using fun i => mem_bins.mp (e i).property
    have hc (i) : (x (f i)).center = (e i).val.1 := (mem_band.mp (hf i)).1
    refine ⟨fun i => (f i,(e i).val.2),fun i => (mem_band.mp (hf i)).2,?_⟩
    intro i j hij h
    apply hij
    apply e.injective
    have hh := congrArg Prod.snd h
    exact Subtype.ext (Prod.ext ((hc i).symm.trans ((congrArg Prod.fst h).trans (hc j)))
      hh)
  rintro ⟨f,hf,hg⟩
  let e (i : Fin n) : s := ⟨((x (f i).1).center,(f i).2),
    mem_bins.mpr ⟨(f i).1,mem_band.mpr ⟨rfl,hf i⟩⟩⟩
  exact Fintype.card_le_of_injective e fun i j hij => by
    by_contra hn
    exact hg hn (congrArg Subtype.val hij)

theorem measurable_level : Measurable (level B) := (Real.measurable_log.div_const _).floor

theorem measurableSet_witness (f : Fin n → Fin m × ℤ) :
    MeasurableSet {x | witness B x f} := by
  have hc (i : Fin n) : Measurable fun x : Fin m → Item => ((x (f i).1).center,(f i).2) :=
    (Item.measurable_center.comp (measurable_pi_apply _)).prodMk measurable_const
  unfold witness
  rw [Set.ofPred_and,Set.ofPred_forall]
  refine MeasurableSet.inter (.iInter fun i => ?_) ?_
  · exact (measurableSet_le ((measurable_level B).comp
      (Item.measurable_first.comp (measurable_pi_apply _))) measurable_const).inter
      (measurableSet_lt measurable_const ((measurable_level B).comp
        ((Item.measurable_last B).comp (measurable_pi_apply _))))
  simp only [Pairwise,Set.ofPred_forall]
  exact .iInter fun i => .iInter fun j => .iInter fun _ =>
    (measurableSet_eq_fun (hc i) (hc j)).compl

theorem measurableSet_ge (m n : ℕ) : MeasurableSet {x : Fin m → Item | n ≤ amount B ⟨m,x⟩} := by
  simp only [exists_witness,Set.ofPred_exists]
  exact .iUnion fun f => measurableSet_witness B f

theorem measurable_amount : Measurable (amount B) := by
  refine measurable_family fun m => measurable_to_countable' fun n => ?_
  have he : (fun x : Fin m → Item => amount B ⟨m,x⟩) ⁻¹' {n} =
      {x | n ≤ amount B ⟨m,x⟩} ∩ {x | n+1 ≤ amount B ⟨m,x⟩}ᶜ := by
    ext x
    simp only [mem_preimage,mem_singleton_iff,mem_inter_iff,mem_compl_iff,mem_ofPred_eq]
    omega
  rw [he]
  exact (measurableSet_ge B m n).inter (measurableSet_ge B m (n+1)).compl

theorem measurable_total : Measurable total :=
  measurable_family fun n => Finset.measurable_fun_sum
    (f := fun i (w : Fin n → Item) => (w i).height) Finset.univ
    (fun i _ => Item.measurable_height.comp (measurable_pi_apply i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
