module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Cover.Privacy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Cover.Screen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Ports

/-! The full history test reads the center and the exterior verbatim.
The mixed annulus hides all fine letters outside the mask. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Cover

open Finset Trace
open Carrier.Balance (tape)
open UniqueCFT.Report (Law)
open scoped Classical

variable {F U C : Type} {V S I W : Finset Site}

def pair (b : U → C) (x : Trace.Pattern (F × U) V) : Trace.Pattern (F × C) V :=
  fun j => ((x j).1,b (x j).2)

theorem mask (S : Finset Site) :
    (slots V (History.first F U) S).Test I W
      (Trace.joint (wall (W \ I) S) (keep (V \ W))) (keep I) Prod.fst := by
  constructor
  · exact fun _ _ hx => keep_iff.mpr fun j hj => hx _ hj _
  · exact fun _ _ he _ hj h => wall_iff.mp he ⟨_,h⟩ hj
  · exact fun _ _ _ he => wall_iff.mpr fun j hj => he _ hj _
  intro x y he hx
  exact Prod.ext he (keep_iff.mpr fun j hj => hx _ (mem_sdiff.mp hj).2 j.property)

variable [Fintype F] [Nonempty F] [Fintype U] [Nonempty U] [Fintype C]
    {K : F → Law U} {b : U → C} {p : Law (Trace.Pattern F V)} {q : Trace.Pattern (F × C) V → ℝ}
    {i : Site} {m n : ℕ} {E : ℝ}

theorem Private.bound (hk : Private K b) (hd : Ports.Draws (tape p K).mass q (pair b))
    (h : ∀ S, Deep (tape p K).mass (slots V (History.first F U) S) i m n E) :
    Shield.Bound q (Trace.window m i) (Trace.window n i) (2*E) := by
  intro S A Y Z _ f a g ht
  let I := Trace.window m i
  let W := Trace.window n i
  have ht' : Disjoint (V \ W) (W \ I) :=
    disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₁).2 (mem_sdiff.mp h₂).1
  rw [← hd.cost]
  refine (transfer (fun x _ => (tape p K).positive x) (wall (W \ I) S)
    (keep I) (keep (V \ W)) (f ∘ pair b) (a ∘ pair b) g ?_ ?_ ?_ ?_).trans
    (mul_le_mul_of_nonneg_left (h S _ _ _ (mask S)) (by norm_num))
  · intro x y he
    exact ht.center _ _ fun j hj => congrArg (fun z => (z.1,b z.2)) (keep_iff.mp he j hj)
  · intro x y he
    exact hk.exterior p ht' (ht.visible _ _ he)
  · intro x y hi hw
    refine ht.short _ _ (fun j hj => congrArg (fun z => (z.1,b z.2)) (keep_iff.mp hi j hj)) ?_
    intro j hj
    obtain ⟨hu,hf⟩ := wall_iff.mp hw j hj
    refine Prod.ext ?_ (congrArg b hu)
    change (if j.val ∈ S then (x j).1 else Classical.choice inferInstance) =
      if j.val ∈ S then (y j).1 else Classical.choice inferInstance
    split
    · exact hf ‹_›
    rfl
  intro x y he hout
  exact ht.long _ _ he fun j hj =>
    congrArg (fun z => (z.1,b z.2)) (keep_iff.mp hout j (mem_sdiff.mpr ⟨j.property,hj⟩))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Cover
end
