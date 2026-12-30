module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Excision

/-! Use the two masks on a joint tape to compare the
log probabilities of the same interior after different exterior
observations. -/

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

open Carrier.Balance (tape part page)

variable [Fintype F] [Fintype C] (p : Law (Trace.Pattern F V)) (K : F → Law C)

theorem page_log (hi : I ⊆ W) (S : Finset Site) (x : Trace.Pattern (F × C) V) :
    part (page K V p x) W I S =
      log (Trace.conditional univ (tape p K).mass (mask (W \ I) S) (mask I S)
        (mask (W \ I) S x) (mask I S x)) := by
  rw [Trace.conditional,section_mass _ hi,
    Real.log_div (key_pos _ _ _).ne' (key_pos _ _ _).ne',mask_mass,mask_mass]
  rfl

theorem page_cost [Nonempty F] {c E : ℝ} (hc : 0 < c)
    (hi : I ⊆ W) (hu : W ⊆ U) (S : Finset Site)
    (h : Bound (tape p K).mass I W E)
    (hl : ∀ x, c ≤ Trace.mass univ (tape p K).mass (mask W S) (mask W S x)) :
    (tape p K).mean (fun x =>
      |part (page K V p x) U I S - part (page K V p x) W I S|) ≤ (1+|log c|)*E := by
  let f := mask (V := V) (F := F) (C := C) (U \ I) S
  let a := mask (V := V) (F := F) (C := C) I S
  let g := retain (V := V) (A := F ⊕ C) (W \ I)
  have hg : g ∘ f = mask (W \ I) S := retain_mask (sdiff_subset_sdiff hu (Subset.refl _)) S
  have he (x) : g (f x) = mask (W \ I) S x := congrFun hg x
  have hb (x) : c ≤ Trace.mass univ (tape p K).mass (Trace.joint (g ∘ f) a)
      (g (f x),a x) := by
    rw [he,hg,section_mass _ hi]
    exact hl x
  have hh := (log_cost (tape p K) f a g hc hb).trans
    (mul_le_mul_of_nonneg_left (h S f a g (mask_test hu I S))
      (add_nonneg zero_le_one (abs_nonneg _)))
  simp_rw [he,hg] at hh
  simp_rw [page_log p K (hi.trans hu),page_log p K hi]
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield
end
