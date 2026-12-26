module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Colour.Linear

/-! Express a list of null labels as an indexed row, then extend the
contraction identity through the list one window at a time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed

open Filter MeasureTheory
open Tensor (point corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open Selector
open Selector.Circle (skew skew_bounds look)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {L : ℕ} {φ : Space → ℝ} {f : Fin N → ℝ} {v : Fin N → ℂ}
  {W A B : List (Paint N)} {d e : Paint N}

def Admits (i : Fin N) (d : Paint N) :=
  ∃ (b : Bool) (g : Fin N → ℝ),
    (∑ c ∈ Finset.univ.erase i, g c ^ 2 ≤ 1) ∧
    (b = true → ∑ c ∈ Finset.univ.erase i, g c ^ 2 = 1) ∧ d = shade i b g d.window

theorem shade_admits {b : Bool} (hf : ∑ c ∈ Finset.univ.erase i, f c ^ 2 ≤ 1)
    (h : b = true → ∑ c ∈ Finset.univ.erase i, f c ^ 2 = 1) (φ : Space → ℝ) :
    Admits i (shade i b f φ) :=
  ⟨b,f,hf,h,by rw [shade_window]⟩

theorem clean_change (h : Clean L (A ++ d :: B)) (he : e.Pure) (hw : e.window = d.window) :
    Clean L (A ++ e :: B) := by
  constructor
  · intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact h.1 t (List.mem_append_left _ ht)
    · rcases List.mem_cons.mp ht with rfl | ht
      · exact ⟨he,hw.symm ▸ (h.1 d (List.mem_append_right _ List.mem_cons_self)).2⟩
      · exact h.1 t (List.mem_append_right _ (List.mem_cons_of_mem _ ht))
  · have h1 : ((A ++ d :: B).map Paint.window).Pairwise
        (fun g h => Disjoint (tsupport g) (tsupport h)) := List.pairwise_map.mpr h.2
    have h2 : (A ++ d :: B).map Paint.window = (A ++ e :: B).map Paint.window := by
      simp [hw]
    rw [h2] at h1
    have h3 := List.pairwise_map.mp h1
    exact h3

theorem clean_first (h : Clean L (.leg v φ :: W)) (u : Fin N → ℂ) :
    Clean L (.leg u φ :: W) := clean_change (A := []) h (e := .leg u φ) trivial rfl

theorem windows_of_clean (h : Clean L (.leg v φ :: W)) :
    Windows L φ (fun k => (W.get k).window) := by
  obtain ⟨h1,h2⟩ := List.pairwise_cons.mp h.2
  refine ⟨(h.1 _ List.mem_cons_self).2,
    fun k => (h.1 _ (List.mem_cons_of_mem _ (List.get_mem W k))).2,
    fun k => h1 _ (List.get_mem W k),fun k l hkl => ?_⟩
  rcases lt_or_gt_of_ne hkl with g | g
  · exact List.pairwise_iff_get.mp h2 _ _ g
  · exact (List.pairwise_iff_get.mp h2 _ _ g).symm

theorem Context.paint_list (H : Context i j β ν)
    (hf : ∑ c ∈ Finset.univ.erase i, f c ^ 2 ≤ 1)
    (h : Clean L (.leg (Circle.null i f) φ :: W)) (hW : ∀ d ∈ W, Admits i d) :
    Solved i j ν L (Circle.null i f) φ W := by
  choose b g h1 h2 h3 using fun k => hW _ (List.get_mem W k)
  let w := fun k => (W.get k).window
  have he : W = paintRow i b g w := by
    rw [paintRow,← List.ofFn_eq_map]
    conv_lhs => rw [← List.ofFn_get W]
    exact congrArg List.ofFn (funext h3)
  have hg : Admissible i g (doubles b) :=
    ⟨h1,fun k hk => h2 k (Finset.mem_filter.mp hk).2⟩
  rw [he]
  exact H.paint_row hf hg (windows_of_clean h)

theorem Context.paint_extend (H : Context i j β ν)
    (hf : ∑ c ∈ Finset.univ.erase i, f c ^ 2 ≤ 1)
    (hA : ∀ d ∈ A, Admits i d) (h : Clean L (.leg (Circle.null i f) φ :: (A ++ B))) :
    Solved i j ν L (Circle.null i f) φ (A ++ B) := by
  induction B generalizing A with
  | nil =>
    rw [List.append_nil] at h ⊢
    exact H.paint_list hf h hA
  | cons d B ih =>
    have h1 (e : Paint N) (he : e.Pure) (hw : e.window = d.window) (ha : Admits i e) :
        Solved i j ν L (Circle.null i f) φ (A ++ e :: B) := by
      have h2 : ∀ t ∈ A ++ [e], Admits i t := by
        intro t ht
        rcases List.mem_append.mp ht with ht | ht
        · exact hA _ ht
        · exact List.mem_singleton.mp ht ▸ ha
      have h3 := clean_change (A := Paint.leg (Circle.null i f) φ :: A) (B := B) (d := d) h he hw
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using ih h2
        (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h3)
    have hd : d.Pure := (h.1 d (List.mem_cons_of_mem _ (List.mem_append_right _
      List.mem_cons_self))).1
    cases d with
    | leg z ψ =>
      refine vector_span (leg_linear A B) i (fun g hg => ?_) z
      exact h1 (shade i false g ψ) trivial rfl (shade_admits hg (by simp) ψ)
    | tensor T ψ =>
      refine tensor_span (tensor_linear A B) H.ne (fun g hg => ?_) T hd.1 hd.2
      exact h1 (shade i true g ψ) (shade_pure _ (fun _ => hg)) rfl
        (shade_admits hg.le (fun _ => hg) ψ)

theorem Context.colour (H : Context i j β ν) : Colour i j ν := by
  intro L v φ W h
  refine vector_span (first_linear W) i (fun f hf => ?_) v
  exact H.paint_extend (A := []) (B := W) hf (by simp) (clean_first h _)


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed
end
