module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing.Sum
public import Mathlib.Probability.Independence.Integration

/-! Integrability of a magnetic Wick sum on a product of windows.
Each contraction removes its two coordinates, so an integrable
two-body kernel suffices at all orders. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Integral

open MeasureTheory ProbabilityTheory Finset
open NonGaussian.Pairing

variable {I X : Type} [LinearOrder I] [MeasurableSpace X] {K : X × X → ℝ}

def pairs (K : X × X → ℝ) (s : Finset I) (x : I → X) : ℝ :=
  pairSum (fun i j => K (x i,x j)) s

theorem measurable (hK : Measurable K) (s : Finset I) : Measurable (pairs K s) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he | hs
    · subst s
      unfold pairs
      simp
    have hi := s.min'_mem hs
    unfold pairs
    simp only [pairSum_step _ hi s.min'_le]
    exact Finset.measurable_fun_sum _ fun j _ =>
      (hK.comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _))).mul
        (ih _ (erase_pair_ssubset hi j))

variable [Inhabited X]

def extend (s : Finset I) (x : s → X) (i : I) :=
  if h : i ∈ s then x ⟨i,h⟩ else default

omit [MeasurableSpace X] in
theorem restricted (s : Finset I) (x : I → X) :
    pairs K s (extend s (fun i => x i.val)) = pairs K s x := by
  refine pairSum_congr s ?_
  intro i hi j hj
  simp only [extend,dite_eq_left hi,dite_eq_left hj]

theorem measurable_extend (s : Finset I) : Measurable (extend (X := X) s) := by
  refine Measurable.of_eval fun i => ?_
  by_cases hi : i ∈ s
  · simpa only [extend,dite_eq_left hi] using! (measurable_pi_apply (X := fun _ : s => X) ⟨i,hi⟩)
  simp only [extend,dite_eq_right hi]
  exact measurable_const

variable [Fintype I] {μ : Measure X} [IsProbabilityMeasure μ]

theorem independent (hK : Measurable K) {i j : I} {s : Finset I} (hi : i ∉ s) (hj : j ∉ s) :
    IndepFun (fun x : I → X => K (x i,x j)) (pairs K s) (Measure.pi (fun _ => μ)) := by
  have hh : iIndepFun (fun k : I => fun x : I → X => x k) (Measure.pi (fun _ => μ)) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => measurable_id.aemeasurable)
  let u : Finset I := {i,j}
  have h₁ : i ∈ u := mem_insert_self _ _
  have h₂ : j ∈ u := mem_insert_of_mem (mem_singleton_self _)
  have hd : Disjoint u s := by simp [u,disjoint_insert_left,hi,hj]
  have hv := hh.indepFun_finset u s hd (fun k => measurable_pi_apply k)
  have hk : Measurable (fun y : u → X => K (y ⟨i,h₁⟩,y ⟨j,h₂⟩)) :=
    hK.comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
  have hr := hv.comp hk ((measurable hK s).comp (measurable_extend s))
  simpa only [Function.comp_def,restricted] using! hr

theorem integrable (hK : Measurable K)
    (h : ∀ i j : I, i ≠ j → Integrable (fun x : I → X => K (x i,x j)) (Measure.pi (fun _ => μ)))
    (s : Finset I) : Integrable (pairs K s) (Measure.pi (fun _ => μ)) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he | hs
    · subst s
      unfold pairs
      simp
    have hi := s.min'_mem hs
    unfold pairs
    simp only [pairSum_step _ hi s.min'_le]
    refine integrable_finsetSum _ fun j hj => ?_
    exact (independent (μ := μ) (s := (s.erase (s.min' hs)).erase j) (i := s.min' hs) (j := j)
      hK (by simp) (by simp)).integrable_mul
      (h _ j (mem_erase.mp hj).1.symm) (ih _ (erase_pair_ssubset hi j))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Integral
