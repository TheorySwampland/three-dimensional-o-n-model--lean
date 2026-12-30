module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Wall

/-! Keep exactly one symbol at each selected site. A
conditional probability for the inner mask is a ratio of the two
corresponding masked word probabilities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield

open Finset MeasureTheory Reference StatisticalMechanics
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Carrier.Tier (Route)
open Real (exp log)
open scoped Classical

variable {F C A Y Z : Type} {V U W I S : Finset Site} {i : Site}
    {m n N : ℕ} {d D κ : ℝ}

def retain (W : Finset Site) (x : Trace.Pattern (Option A) V) : Trace.Pattern (Option A) V :=
  fun j => if j.val ∈ W then x j else none

def select (S : Finset Site) (i : Site) (x : F × C) : F ⊕ C :=
  if i ∈ S then .inl x.1 else .inr x.2

def mask (W S : Finset Site) (x : Trace.Pattern (F × C) V) : Trace.Pattern (Option (F ⊕ C)) V :=
  retain W fun j => some (select S j.val (x j))

variable {x y : Trace.Pattern (F × C) V}

theorem mask_eq : mask W S x = mask W S y ↔ Agrees W S x y := by
  constructor
  · intro h j hj
    have he := congrFun h j
    by_cases hs : j.val ∈ S
    · exact ⟨fun _ => by simpa [mask,retain,select,hj,hs] using he,
        fun hc => (hc hs).elim⟩
    exact ⟨fun hf => (hs hf).elim,fun _ => by simpa [mask,retain,select,hj,hs] using he⟩
  intro h
  funext j
  by_cases hj : j.val ∈ W
  · by_cases hs : j.val ∈ S
    · simp only [mask,retain,select,ite_eq_left hj,ite_eq_left hs,(h j hj).1 hs]
    simp only [mask,retain,select,ite_eq_left hj,ite_eq_right hs,(h j hj).2 hs]
  simp only [mask,retain,ite_eq_right hj]

theorem retain_mask (h : W ⊆ U) (S : Finset Site) :
    retain W ∘ mask (V := V) (F := F) (C := C) U S = mask W S := by
  funext x j
  by_cases hj : j.val ∈ W
  · simp only [Function.comp_apply,mask,retain,ite_eq_left hj,ite_eq_left (h hj)]
  simp only [Function.comp_apply,mask,retain,ite_eq_right hj]

theorem joint_eq (h : I ⊆ W) :
    Trace.joint (mask (W \ I) S) (mask I S) x = Trace.joint (mask (W \ I) S) (mask I S) y ↔
      mask W S x = mask W S y := by
  simp only [Trace.joint,Prod.mk.injEq,mask_eq]
  refine ⟨fun ⟨h₁,h₂⟩ j hj => ?_,fun ht =>
    ⟨fun j hj => ht j (mem_sdiff.mp hj).1,fun j hj => ht j (h hj)⟩⟩
  by_cases hi : j.val ∈ I
  · exact h₂ j hi
  exact h₁ j (mem_sdiff.mpr ⟨hj,hi⟩)

theorem mask_test [Nonempty F] (hw : W ⊆ U) (I S : Finset Site) :
    Test I W S (mask (V := V) (F := F) (C := C) (U \ I) S) (mask I S) (retain (W \ I)) := by
  let g := retain (V := V) (A := F ⊕ C) (W \ I)
  let f := mask (V := V) (F := F) (C := C) (U \ I) S
  have he : g ∘ f = mask (W \ I) S :=
    retain_mask (sdiff_subset_sdiff hw (Subset.refl I)) S
  have eq (x y : Trace.Pattern (F × C) V) : g (f x) = g (f y) ↔ Agrees (W \ I) S x y := by
    change (g ∘ f) x = (g ∘ f) y ↔ _
    rw [he,mask_eq]
  constructor
  · intro x y h
    exact mask_eq.mpr fun j hj => by rw [h j hj]; simp
  · exact fun x y => (eq x y).mp
  · refine fun x y _ ht => (eq x y).mpr fun j hj => ?_
    have hh := ht j hj
    exact ⟨fun hs => by simpa [Trace.shown,hs] using congrArg Prod.fst hh,
      fun _ => by simpa only [Trace.shown] using congrArg Prod.snd hh⟩
  intro x y ht hh
  refine mask_eq.mpr fun j hj => ?_
  by_cases hp : j.val ∈ W
  · exact (eq x y).mp ht j (mem_sdiff.mpr ⟨hp,(mem_sdiff.mp hj).2⟩)
  rw [hh j hp]
  simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield
end
