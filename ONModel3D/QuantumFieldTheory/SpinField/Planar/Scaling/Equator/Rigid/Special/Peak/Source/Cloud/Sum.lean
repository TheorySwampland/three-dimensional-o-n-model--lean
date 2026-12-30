module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Remove

/-! Integrate the selected edges in the order given by the
pigeonhole principle. Summing over all choices gives an explicit
bound exponential in the number of points times the number of
directed graphs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point Config)
open scoped Topology ENNReal

namespace Prices

variable {μ : Measure (Point 2)} {C : ℝ≥0∞} (P : Prices μ C) {n : ℕ}

def ticket (x : Config 2 n) (i j : Fin n) :=
  if j = i then P.one (x i) else P.pair (x i) (x j)

def total (x : Config 2 n) := ∏ i, ∑ j, P.ticket x i j

theorem total_eq (x : Config 2 n) :
    P.total x = ∑ f : Fin n → Fin n, P.graph Finset.univ f x := by
  rw [total, Fintype.prod_sum]
  rfl

theorem total_measurable (n : ℕ) : Measurable (P.total (n := n)) := by
  simp_rw [show P.total (n := n) = fun x => ∑ f : Fin n → Fin n, P.graph Finset.univ f x
    by funext x; exact P.total_eq x]
  exact Finset.measurable_sum _ fun _ _ => P.graph_measurable _ _

variable [SigmaFinite μ]

theorem graph_bound (s : Finset (Fin n)) (f : Fin n → Fin n) (x : Config 2 n) :
    lmarginal (fun _ : Fin n => μ) s (P.graph s f) x ≤ (C + C)^s.card := by
  induction s using Finset.strongInductionOn generalizing f with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hs
    · simp [graph]
    obtain ⟨i, hi, hb⟩ := exists_vertex f hs
    let t := s.erase i
    let g := remove f i
    have ht : t ⊂ s := Finset.erase_ssubset hi
    have he : t.card + 1 = s.card := Finset.card_erase_add_one hi
    rw [lmarginal_erase' _ (P.graph_measurable s f) hi, ← he, pow_succ']
    refine (lmarginal_mono (s := t) (μ := fun _ : Fin n => μ)
      (f := fun z => ∫⁻ y, P.graph s f (Function.update z i y) ∂μ)
      (g := fun z => (C + C) * P.graph t g z)
      (fun z => P.remove_bound z hi hb) x).trans ?_
    have hm : Measurable (fun y => P.graph t g (Function.updateFinset x t y)) :=
      (P.graph_measurable t g).comp (f := Function.updateFinset x t) measurable_updateFinset
    rw [lmarginal, lintegral_const_mul _ hm]
    exact mul_le_mul_right (ih t ht g) _

theorem total_bound (n : ℕ) :
    (∫⁻ x : Config 2 n, P.total x ∂Measure.pi (fun _ => μ)) ≤
      (n : ℝ≥0∞)^n * (C + C)^n := by
  simp_rw [P.total_eq]
  rw [lintegral_finsetSum _ (fun _ _ => P.graph_measurable _ _)]
  refine (Finset.sum_le_sum (g := fun _ => (C + C)^n) fun f _ => ?_).trans_eq ?_
  · have h := P.graph_bound Finset.univ f 0
    simpa only [lmarginal_univ, Finset.card_univ, Fintype.card_fin] using h
  simp [Finset.sum_const, nsmul_eq_mul]

end Prices


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud
end
