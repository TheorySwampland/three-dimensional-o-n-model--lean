module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Recovery.Weight

/-! The monotone complement of an amplitude monomial is the sum
of its slots minus the monomial. Counting slots with multiplicity
implements the derivative bound in continuity/resample.md also
when a coordinate is repeated. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Recovery

open MeasureTheory Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Activation (Record pr continuous_pr measurable_pr)
open Replacement (Controlled)
open scoped unitInterval Topology InnerProductSpace

variable {N : ℕ+} {i j : Fin N}

variable {k : ℕ} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {D : Finset Site} {H : C(Record i j,ℝ)}

theorem prod_change_le {α : Type} (S : Finset α) {f g : α → ℝ}
    (hf : ∀ a, 0 ≤ f a) (hg : ∀ a, g a ≤ 1) (h : ∀ a, f a ≤ g a) :
    (∏ a ∈ S, g a) - ∏ a ∈ S, f a ≤ ∑ a ∈ S, (g a - f a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    rw [Finset.prod_insert hx,Finset.prod_insert hx,Finset.sum_insert hx]
    have ha := mul_le_of_le_one_right (sub_nonneg.mpr (h x))
      (Finset.prod_le_one₀ (s := S) (fun a _ => (hf a).trans (h a)) (fun a _ => hg a))
    have hb := mul_le_of_le_one_left (sub_nonneg.mpr
      (Finset.prod_le_prod₀ (s := S) (fun a _ => hf a) (fun a _ => h a)))
      ((h x).trans (hg x))
    linarith only [ha,hb,ih]

def product (D : Finset Site) (p : Fin k → Site) : Test D :=
  ∏ r, siteTest D (p r)

theorem product_apply (D : Finset Site) (p : Fin k → Site) (t : ↥D → I) :
    product D p t = ∏ r, atSite D (p r) t := by
  rw [product,ContinuousMap.prod_apply]
  rfl

theorem product_monotone (D : Finset Site) (p : Fin k → Site) : Monotone (product D p) := by
  intro u v hu
  rw [product_apply,product_apply]
  exact Finset.prod_le_prod₀ (fun r _ => (atSite_bounds D (p r) u).1)
    (fun r _ => monotone_atSite D (p r) hu)

theorem complement_monotone (D : Finset Site) (p : Fin k → Site) :
    Monotone ((∑ r, siteTest D (p r)) - product D p : Test D) := by
  intro u v huv
  have he := prod_change_le Finset.univ (f := fun r => atSite D (p r) u)
    (g := fun r => atSite D (p r) v) (fun r => (atSite_bounds _ _ _).1)
    (fun r => (atSite_bounds _ _ _).2) (fun r => monotone_atSite D (p r) huv)
  rw [Finset.sum_sub_distrib] at he
  simp only [ContinuousMap.sub_apply,ContinuousMap.sum_apply,siteTest,ContinuousMap.coe_mk,
    product_apply]
  linarith only [he]

theorem gap_product_le (h : i ≠ j) (hb : 0 < β) (hm : spontaneousMagnetization N β = 0)
    (hν : Controlled β ν) (hh : ∀ U, 0 ≤ H U) (D : Finset Site) (p : Fin k → Site) :
    gap i j β ν D H (product D p) ≤ ∑ r, gap i j β ν D H (siteTest D (p r)) := by
  have he := gap_nonneg h hb hm hν hh (complement_monotone D p)
  rw [map_sub,map_sum] at he
  exact sub_nonneg.mp he

theorem gap_product (h : i ≠ j) (hb : 0 < β) (hm : spontaneousMagnetization N β = 0)
    (hν : Controlled β ν) (hs : Saturated i j β ν) (hh : ∀ U, 0 ≤ H U) (p : Fin k → Site) :
    Tendsto (fun D => gap i j β ν D H (product D p)) atTop (𝓝 0) := by
  have ht := tendsto_finsetSum Finset.univ fun r _ => gap_site h hb hm hν hs hh (p r)
  rw [Finset.sum_const_zero] at ht
  exact squeeze_zero (fun D => gap_nonneg h hb hm hν hh (product_monotone D p))
    (fun D => gap_product_le h hb hm hν hh D p) ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Recovery
end
