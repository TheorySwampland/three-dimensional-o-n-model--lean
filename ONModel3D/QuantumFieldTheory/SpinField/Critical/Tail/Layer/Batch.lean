module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer.Count
import Mathlib.Analysis.Convex.Integral

/-! Simultaneous translates of two-layer readings and their accumulated
log weight, with the seam removed before applying the surface comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open scoped Topology InnerProductSpace

variable {N : ℕ+} {Q k d : ℕ} {ρ : ProbabilityMeasure (Pair N)}

abbrev DoublePatch (N : ℕ+) (Q : ℕ) := Patch N Q × Patch N Q

def layers (Q : ℕ) (a : Site) (p : Pair N) : DoublePatch N Q :=
  (read Q a p,read Q (a+step) p)

theorem continuous_layers (N : ℕ+) (Q : ℕ) (a : Site) : Continuous (layers (N := N) Q a) :=
  (continuous_read N Q a).prodMk (continuous_read N Q (a+step))

theorem layers_translate (Q : ℕ) (a : Site) (p : Pair N) :
    layers Q 0 (translatePair a p) = layers Q a p := by
  apply Prod.ext <;> funext i <;> simp [layers,read,translatePair,shift,add_assoc]

theorem Stationary.integral_layers (ht : Stationary ρ) (a : Site)
    (H : C(DoublePatch N Q,ℝ)) :
    (∫ p, H (layers Q a p) ∂ρ.toMeasure) = ∫ p, H (layers Q 0 p) ∂ρ.toMeasure := by
  have he := integral_map (μ := ρ.toMeasure) (ht a).measurable.aemeasurable
    (H.continuous.comp (continuous_layers N Q 0)).aestronglyMeasurable
  simp only [(ht a).map_eq,Function.comp_apply,layers_translate] at he
  exact he.symm

variable (H : C(DoublePatch N Q,ℝ))

def batch (S : Finset (Position k d)) (p : Pair N) : ℝ :=
  ∑ i ∈ S, H (layers Q (anchor k Q d i) p)

theorem continuous_batch (S : Finset (Position k d)) : Continuous (batch H S) :=
  continuous_finsetSum _ fun i _ => H.continuous.comp (continuous_layers N Q (anchor k Q d i))

theorem local_batch (hk : Q+3 ≤ halfSide k) :
    Local (box (radius k+1)) (batch H (interior k Q d)) := by
  intro p q he
  apply Finset.sum_congr rfl
  intro i hi
  apply congrArg H
  exact Prod.ext (funext fun x => Prod.ext (he _ (interior_mem hk hi x).1).1
    (he _ (interior_mem hk hi x).1).2) (funext fun x =>
      Prod.ext (he _ (interior_mem hk hi x).2).1 (he _ (interior_mem hk hi x).2).2)

theorem batch_seam (hQ : 0 < Q) (hk : Q+3 ≤ halfSide k) (h : 2^(k+2) = d*Q)
    (p : Pair N) :
    |batch H (Finset.univ : Finset (Position k d)) p - batch H (interior k Q d) p| ≤
      area k Q * ‖H‖ := by
  unfold batch
  rw [← Finset.sum_sdiff (Finset.subset_univ (interior k Q d)),add_sub_cancel_right]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ ‖H‖ fun i _ => ?_).trans ?_
  · exact (Real.norm_eq_abs _).symm.le.trans (H.norm_coe_le_norm _)
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (seam_le_area hQ hk h) (norm_nonneg _)

theorem exp_integral_layers_le (ht : Stationary ρ) (k d : ℕ) :
    Real.exp ((2^(k+2):ℝ) * ((d*d:ℕ):ℝ) * ∫ p, H (layers Q 0 p) ∂ρ.toMeasure) ≤
      ∫ p, Real.exp (batch H (Finset.univ : Finset (Position k d)) p) ∂ρ.toMeasure := by
  have hc := continuous_batch H (Finset.univ : Finset (Position k d))
  have ha := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (μ := ρ.toMeasure) (f := batch H (Finset.univ : Finset (Position k d)))
    (Eventually.of_forall fun _ => Set.mem_univ _)
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hc.rexp.integrable_of_hasCompactSupport (.of_compactSpace _))
  have hi (i : Position k d) :
      Integrable (fun p => H (layers Q (anchor k Q d i) p)) ρ.toMeasure :=
    (H.continuous.comp (continuous_layers N Q _)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  unfold batch at ha
  rw [integral_finsetSum _ (fun i _ => hi i)] at ha
  simpa only [batch,ht.integral_layers,Finset.sum_const,Finset.card_univ,Position,
    Fintype.card_prod,ZMod.card,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,
    Nat.cast_pow,Nat.cast_ofNat] using ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer
end
