module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.AtLetterProduct
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Punctured

/-! Genuine letter substitutions can be iterated on a finite box.
They remove the substituted sites from the support of any finite test
and pass to strong moment limits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local

open Reference MeasureTheory Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open LocalTest (regular regular_word atLetter atLetter_apply atLetter_mask atLetter_fixed eliminate
  flag condition_expand cut_ae reverse undoLetter Strong times restrictTest regular_moment)
open scoped ENNReal Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

def tableTest (e : Estimates hk) (T : Finset Site) (f : (↥T → A) → ℝ) : regular hk :=
  ∑ y, f y • (⟨_,regular_word e T y⟩ : regular hk)

@[simp] theorem tableTest_val (e : Estimates hk) (T : Finset Site) (f : (↥T → A) → ℝ) :
    (tableTest e T f).val = (Hilbert.tests q).expand T f := by
  simp only [tableTest,Tests.expand,Submodule.coe_sum,Submodule.coe_smul_of_tower]

def fillTable {i : Site} (T : Finset Site) (x : ↥({i} : Finset Site) → A)
    (y : ↥(T.erase i) → A) (j : ↥T) : A :=
  if h : j.val = i then x ⟨i,mem_singleton_self i⟩
  else y ⟨j.val,mem_erase.mpr ⟨h,j.property⟩⟩

theorem atLetter_table (e : Estimates hk) (T : Finset Site) (f : (↥T → A) → ℝ)
    (i : Site) (x : ↥({i} : Finset Site) → A) :
    atLetter e i x (tableTest e T f) =
      tableTest e (T.erase i) (fun y => f (fillTable T x y)) := by
  let F := tableTest e T f
  let g := fun y => f (fillTable T x y)
  let G := tableTest e (T.erase i) g
  have hF : ⇑F.val =ᵐ[q.toMeasure] f ∘ T.restrict := by
    rw [show F.val = _ from tableTest_val e T f]
    exact Terminal.evaluate_word q T f
  have hG : ⇑G.val =ᵐ[q.toMeasure] g ∘ (T.erase i).restrict := by
    rw [show G.val = _ from tableTest_val e (T.erase i) g]
    exact Terminal.evaluate_word q (T.erase i) g
  have hmask : flag {i} x F = flag {i} x G := by
    apply Subtype.ext
    apply Lp.ext
    change ⇑(LocalTest.cut {i} x F.val) =ᵐ[q.toMeasure]
      ⇑(LocalTest.cut {i} x G.val)
    filter_upwards [cut_ae {i} x F.val,cut_ae {i} x G.val,hF,hG] with ω h₁ h₂ h₃ h₄
    rw [h₁,h₂]
    split
    · next hω =>
      rw [h₃,h₄]
      apply congrArg f
      funext j
      by_cases hj : j.val = i
      · simpa only [Finset.restrict,fillTable,dite_eq_left hj,hj] using
          congrFun hω ⟨i,mem_singleton_self i⟩
      · simp only [Finset.restrict,fillTable,dite_eq_right hj]
    · rfl
  have hg : eliminate e i G = G := by
    apply Subtype.ext
    change LocalTest.condition q i G.val = G.val
    rw [show G.val = _ from tableTest_val e (T.erase i) g]
    exact condition_expand (notMem_erase _ _) g
  exact (atLetter_mask e i x F G hmask).trans (atLetter_fixed e i x hg)

theorem atLetter_strong (e : Estimates hk) (i : Site) (x : ↥({i} : Finset Site) → A)
    {u : ℕ → regular hk} {f : regular hk} (h : Strong hk u f) :
    Strong hk (fun n => atLetter e i x (u n)) (atLetter e i x f) := by
  simpa only [atLetter_apply] using
    (((Strong.fixed (reverse e (undoLetter e i x))).product h).mark e {i} x).projected e i

def fill (e : Estimates hk) (a : Site → A) : List Site → Module.End ℝ (regular hk)
  | [] => LinearMap.id
  | i :: l => (atLetter e i (fun _ => a i)).comp (fill e a l)

theorem fill_table (e : Estimates hk) (a : Site → A) (l : List Site)
    (T : Finset Site) (f : (↥T → A) → ℝ) :
    ∃ g : (↥(T \ l.toFinset) → A) → ℝ,
      (fill e a l (tableTest e T f)).val = (Hilbert.tests q).expand (T \ l.toFinset) g := by
  classical
  induction l with
  | nil =>
    rw [List.toFinset_nil,Finset.sdiff_empty]
    exact ⟨f,tableTest_val e T f⟩
  | cons i l ih =>
    obtain ⟨g,hg⟩ := ih
    have he : fill e a l (tableTest e T f) = tableTest e (T \ l.toFinset) g :=
      Subtype.ext (hg.trans (tableTest_val e _ g).symm)
    have hs : T \ (i :: l).toFinset = (T \ l.toFinset).erase i := by
      ext j
      simp [and_left_comm,not_or]
    simp only [fill,LinearMap.comp_apply,he,atLetter_table,tableTest_val]
    rw [hs]
    exact ⟨_,rfl⟩

theorem fill_mark (e : Estimates hk) (a : Site → A) (l : List Site) (B : Finset Site)
    (h : ∀ i ∈ l, i ∈ B) (f : regular hk) :
    flag B (fun i => a i) (fill e a l f) = flag B (fun i => a i) f := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have hb : ({i} : Finset Site) ⊆ B := singleton_subset_iff.mpr (h i (List.mem_cons_self ..))
    have hm (g : regular hk) :
        flag B (fun j => a j) (flag {i} (fun _ => a i) g) = flag B (fun j => a j) g := by
      apply Subtype.ext
      change LocalTest.cut B (fun j => a j) (LocalTest.cut {i} (fun _ => a i) g.val) = _
      rw [LocalTest.cut_commute,LocalTest.nested hb]
      have he : project hb (fun j => a j) = fun _ => a i := by
        funext j
        exact congrArg a (Finset.mem_singleton.mp j.property)
      rw [ite_eq_left he]
      rfl
    simp only [fill,LinearMap.comp_apply]
    rw [← hm (atLetter e i (fun _ => a i) (fill e a l f)),LocalTest.flag_atLetter,hm]
    exact ih (fun j hj => h j (List.mem_cons_of_mem _ hj))

theorem fill_strong (e : Estimates hk) (a : Site → A) (l : List Site)
    {u : ℕ → regular hk} {f : regular hk} (h : Strong hk u f) :
    Strong hk (fun n => fill e a l (u n)) (fill e a l f) := by
  induction l with
  | nil => exact h
  | cons i l ih => exact atLetter_strong e i (fun _ => a i) ih

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local
end
