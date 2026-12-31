module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Step.Direct

/-! Initial readers and their uncompressed updates are supported on
plain diagrams. Reweighting old marks does not affect them. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Reading

open Network Network.Flow Finset Critical MeasureTheory
open Slot (Room Mass Local point)
open Reference (Reader)
open scoped Classical

variable {κ A Θ : Type} [Fintype A] [Fintype Θ] {F : Network.Flow.Frame κ}
    {u q d γ σ : ℝ} {η : Wide} {g : Layout F u q}
    {Y : A → Mass F u} {T : Reader A} {μ : FieldLaw 2}
    {m n : ℕ} {W : Mass F u}

def Ordinary (η : Wide) (M : Mass F u) : Prop :=
  ∀ L, (∀ w : Local F u, Plain w.val → N.eval _ (point η w) L = 0) → N.eval _ M L = 0

theorem ordinary (hr : Represents g η d Y T) (hm : FirstZero.RegularLaw μ) (a : A) :
    Ordinary η (Y a) := by
  intro L hL
  have hz : Exterior g η d μ L (fun _ => 0) := by
    refine Exterior.of_pair hm (memLp_const 0) ?_
    intro k c f _
    have he (x) : g.reading η (fun j => ⇑(f j)) d L c x = 0 := by
      rw [Layout.reading]
      split_ifs with hx
      · have hp : Plain (g.diagram c x).val := Window.graph_plain g (y := draw c x) hx
        rw [hL _ hp,mul_zero]
      rfl
    simp only [he,mul_zero,integral_zero]
  rw [hr.pair μ L _ hz]
  simp

theorem Ordinary.test (h : Ordinary η W) {f : Mass F u → ℝ} (hf : Tested f)
    (ht : ∀ w : Local F u, Plain w.val → f (point η w) = 0) : f W = 0 := by
  obtain ⟨L,hL⟩ := hf
  exact (hL W).trans (h _ (fun w hw => (hL _).symm.trans (ht w hw)))

theorem Ordinary.smul (h : Ordinary η W) (r : ℝ) : Ordinary η (r • W) := by
  intro L hL
  rw [map_smul,_root_.smul_apply,h L hL,smul_zero]

theorem Ordinary.sum {ι : Type} (s : Finset ι) {M : ι → Mass F u}
    (h : ∀ i, Ordinary η (M i)) : Ordinary η (∑ i ∈ s, M i) := by
  intro L hL
  rw [map_sum,_root_.sum_apply]
  exact sum_eq_zero fun i _ => h i L hL

theorem Ordinary.shrink (h : Room F u η γ) (n : ℕ) (hw : Ordinary η W) :
    Ordinary η (Window.shrink h n W) := by
  intro L hL
  refine hw.test (Window.shrink_tested h n L) (fun w hp => ?_)
  rw [Window.shrink_point]
  exact hL _ (Mark.plain_scale _ hp)

theorem Ordinary.product (S : Placement.Layout F u u n)
    (hA : 1 ≤ F.protect) (hu : u < 1/2) {M : Fin n → Mass F u}
    (h : ∀ i, Ordinary η (M i)) :
    Ordinary η (S.product η hA hu M) := by
  intro L hL
  have hh (s : Finset (Fin n)) (y : Fin n → Mass F u)
      (hy : ∀ i, if i ∈ s then y i = M i else ∃ w : Local F u, Plain w.val ∧ y i = point η w) :
      N.eval _ (S.product η hA hu y) L = 0 := by
    induction s using Finset.induction_on generalizing y with
    | empty =>
      simp only [notMem_empty,ite_false] at hy
      choose w hw he using hy
      rw [funext he,S.product_point]
      refine hL _ (Window.stack_plain (S.families w) (fun i j => ?_))
      exact (Placement.marks_shift _ _).trans (Mark.plain_scale (S.scale i) (hw i) j)
    | @insert i s hi ih =>
      have he := hy i
      rw [ite_eq_left (mem_insert_self ..)] at he
      have ht := (h i).test (product_tested S η hA hu y i L)
      have hp (w : Local F u) (hw : Plain w.val) :
          N.eval _ (S.product η hA hu (Function.update y i (point η w))) L = 0 := by
        refine ih _ (fun j => ?_)
        by_cases hj : j = i
        · subst j
          rw [ite_eq_right hi,Function.update_self]
          exact ⟨w,hw,rfl⟩
        rw [Function.update_of_ne hj]
        simpa only [mem_insert,hj,false_or] using hy j
      simpa only [← he,Function.update_eq_self] using ht hp
  exact hh univ M (fun j => by rw [ite_eq_left (mem_univ j)])

theorem direct_ordinary (S : Report.Step F u d σ m A Θ)
    (hr : Represents g η d Y T) (hm : FirstZero.RegularLaw μ) (a : A) :
    Ordinary η (Step.direct S η Y a) := by
  unfold Step.direct
  refine Ordinary.sum _ (fun _ => Ordinary.sum _ (fun _ => Ordinary.sum _ (fun _ => ?_)))
  refine Ordinary.smul (Ordinary.product _ _ _ (fun _ => ?_)) _
  unfold Step.raw
  exact Ordinary.sum _ (fun j => (ordinary hr hm j).smul _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Reading
end
