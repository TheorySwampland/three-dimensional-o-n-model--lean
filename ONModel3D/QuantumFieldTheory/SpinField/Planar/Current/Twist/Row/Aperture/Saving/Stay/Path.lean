module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Stay.Primitive

/-! A time mark in a specified word may be placed at any of its
visits to the selected set. The table at the mark separates the
chronological prefix from the rest of the word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Stay

open MeasureTheory NonGaussian Bridge Bridge.Chain
open scoped ENNReal Classical

variable {I : Type} [DecidableEq I] {K : (I → ℝ) → Reading I}

def stamp (K : (I → ℝ) → Reading I) (i : I) (u v : List I) :=
  integrate (u++[i]) (fun p => integrate (i::v) (K p) p)

theorem measurable_stamp (hk : Measurable (Function.uncurry K)) (i : I) (u v : List I) :
    Measurable (stamp K i u v) :=
  measurable_integrate _ (measurable_integrate' _ (F := K) hk measurable_id)

variable [Fintype I]

def slots (K : (I → ℝ) → Reading I) (i : I) (w : List I) (q : I → ℝ) :=
  ∑' u, ∑' v, if u++i::v = w then stamp K i u v q else 0

def tally (Y : Finset I) (K : (I → ℝ) → Reading I) (w : List I) (q : I → ℝ) :=
  ∑ i ∈ Y, slots K i w q

omit [Fintype I] in
private theorem measured (hk : Measurable (Function.uncurry K)) (i : I) (u v w : List I) :
    Measurable fun p => if u++i::v = w then stamp K i u v p else 0 :=
  Measurable.ite (by by_cases h : u++i::v = w <;> simp [h])
    (measurable_stamp hk i u v) measurable_const

theorem measurable_slots (hk : Measurable (Function.uncurry K)) (i : I) (w : List I) :
    Measurable (slots K i w) :=
  Measurable.tsum fun u => Measurable.tsum fun v => measured hk i u v w

private theorem rear (hk : Measurable (Function.uncurry K)) (i a : I)
    (w : List I) (q : I → ℝ) :
    (∑' u, ∑' v, if u++i::v = w then stamp K i (a::u) v q else 0) =
      primitive a (slots K i w) q := by
  symm
  refine (integrate_sum [a] (f := fun u p => ∑' v, if u++i::v = w then
    stamp K i u v p else 0) (fun u => Measurable.tsum fun v => measured hk i u v w) q).trans ?_
  refine tsum_congr fun u => ?_
  rw [integrate_sum [a] (f := fun v p => if u++i::v = w then stamp K i u v p else 0)
      (fun v => measured hk i u v w)]
  refine tsum_congr fun v => ?_
  by_cases h : u++i::v = w
  · simp only [ite_eq_left h]
    rfl
  simp [h,integrate,primitive]

theorem slots_cons (hk : Measurable (Function.uncurry K)) (i a : I)
    (w : List I) (q : I → ℝ) :
    slots K i (a::w) q = (if i = a then stamp K i [] w q else 0) +
      primitive a (slots K i w) q := by
  rw [slots,tsum_list]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [tsum_eq_single w fun v hv => by simp [hv]]
    simp
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · simpa only [List.cons_append,List.cons.injEq,true_and] using rear hk i a w q
  exact fun j _ hj => by simp [hj]

theorem tally_cons (hk : Measurable (Function.uncurry K)) (Y : Finset I) (a : I)
    (w : List I) (q : I → ℝ) :
    tally Y K (a::w) q = (if a ∈ Y then stamp K a [] w q else 0) +
      primitive a (tally Y K w) q := by
  simp only [tally,slots_cons hk,Finset.sum_add_distrib,Finset.sum_ite_eq']
  congr 1
  simp only [primitive]
  exact (lintegral_finsetSum Y fun i _ =>
    (measurable_slots hk i w).comp (measurable_change a q)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Stay
end
