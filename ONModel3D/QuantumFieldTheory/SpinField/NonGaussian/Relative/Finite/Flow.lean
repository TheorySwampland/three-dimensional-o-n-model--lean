module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Flow
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Marked.Odd

/-! Read the residual graph in lattice coordinates. The marks and
the two endpoint masses use the same finite occupation measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative

open MeasureTheory Bridge Bridge.Arm Bridge.Occupation Weak
open StatisticalMechanics.PhaseDiagram XY
open scoped ENNReal

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {g : Bridge.Graph I E} {q : I → ℝ} {f : Site → I} {a : I} {w t x : Site}

def clock (f : Site → I) : Clock (History I) where
  w x := time (f x)
  bound x := time_bound (f x)
  meas x := time_measurable (f x)

def family (g : Bridge.Graph I E) (q : I → ℝ) (a : I) (f : Site → I) (t : Site) :=
  Marked.law g q a (f t)

omit [DecidableEq I] in
theorem plain_response (g : Bridge.Graph I E) (hw : f w = a) (ht : q (f t) = 1) :
    response g q a (f t) = Real.sqrt (q a) * (State.ofGraph g q f).pair t w := by
  simp only [State.pair,State.ofGraph,map_div,relabel_evaluation,hw]
  rw [response,ht,Real.sqrt_one,mul_one,← Current.fourier_inv,inv_div]

omit [DecidableEq I] in
theorem visit_response (g : Bridge.Graph I E) (hw : f w = a) (ht : q (f t) = 1) (hx : q (f x) = 1) :
    pairResponse g q a (f t) (f x) =
      Real.sqrt (q a) * (State.ofGraph g q f).visit x w t := by
  simp only [State.visit,State.ofGraph,map_div,map_mul,map_pow,relabel_evaluation,hw]
  rw [pairResponse_eq,ht,hx,Real.sqrt_one,mul_one,mul_one,← Current.fourier_inv,inv_div]

theorem flow (g : Bridge.Graph I E) (h₀ : 0 ≤ q) (h₁ : q ≤ 1) {A : Finset Site}
    (loc : I → Site) (hf : ∀ z ∈ A, loc (f z) = z)
    (hw : f w = a) (hs : ∀ z ∈ A, q (f z) = 1) :
    Flow (clock f) (family g q a f) (State.ofGraph g q f) A w (Real.sqrt (q a)) := by
  refine ⟨Real.sqrt_nonneg _,fun t ht => ?_,fun x hx t ht => ?_,?_⟩
  · exact (Marked.law_real g a (f t) h₀).trans (plain_response g hw (hs t ht))
  · exact (Marked.integral_time g h₀ h₁ a (f t) (f x) (hs x hx)).trans
      (by rw [visit_response g hw (hs t ht) (hs x hx)])
  intro t ht m hm y hy B hB hh
  have ho : Odd (List.ofFn (f ∘ y)).length := by rwa [List.length_ofFn]
  have hu : ∀ z ∈ List.ofFn (f ∘ y), q z = 1 := by
    intro z hz
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hz
    exact hs _ (hy j)
  suffices (∫ u, ((List.ofFn (f ∘ y)).map fun z => time z u).prod
      ∂Marked.law g q a (f t)) ≤ B by
    simpa only [List.map_ofFn,List.prod_ofFn,Function.comp_apply,clock,family] using this
  refine Marked.odd g h₀ h₁ a (hs t ht) _ ho hu hB ?_
  intro X Y hxy he
  have hp := hxy.map loc
  rw [List.map_ofFn,List.map_append,show loc ∘ (f ∘ y) = y from funext (fun j => hf _ (hy j))] at hp
  have heq (L : List I) (hl : L ⊆ X++Y) : (L.map loc).map f = L := by
    rw [List.map_map]
    refine List.map_congr_left ?_ |>.trans (List.map_id L)
    intro z hz
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp (hxy.mem_iff.mpr (hl hz))
    simp only [Function.comp_apply,hf _ (hy j),id]
  have he' := hh (X.map loc) (Y.map loc) hp (by simpa using he)
  simpa only [State.ofGraph,Weak.source,map_div,map_mul,map_pow,relabel_evaluation,
    relabel_labels,hw,heq X (fun _ hz => List.mem_append_left _ hz),
    heq Y (fun _ hz => List.mem_append_right _ hz)] using he'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative
end
