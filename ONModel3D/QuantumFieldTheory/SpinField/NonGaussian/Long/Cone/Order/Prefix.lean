module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Miss

/-! The distance of a clock from a constant, read either at the end of a prefix or after the complete chain. The two readings differ by the chains with one more mark after the prefix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order

open MeasureTheory
open Bridge Bridge.Chain Bridge.Chain.Marks
open scoped ENNReal
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Bridge.Graph I E)
  {σ τ ψ w : I → ℝ≥0∞} {q r : I → ℝ} {u : I} {X : Reading I} {N R : List (I → ℝ≥0∞)} {α : ℝ≥0∞}

/-- A function of the prefix radii along the chain with the marks N before and R after the cut. -/
def pre (σ : I → ℝ≥0∞) (N R : List (I → ℝ≥0∞)) (τ : I → ℝ≥0∞) (X : Reading I) (q : I → ℝ) :
    ℝ≥0∞ :=
  start σ (walk g N fun u r => X r * walk g R (stop g τ (Z g)) u r) q / Z g q

theorem load_walk (hq : 0 ≤ q) (l : List (I → ℝ≥0∞)) :
    load g σ l τ q = start σ (walk g l (stop g τ (Z g))) q / Z g q := by
  rw [← final_one g hq]
  simp only [final,one_mul]

theorem pre_leg (hq : 0 ≤ q) : pre g σ N [] τ X q = mass g σ N (fun u r => X r * leg g τ u r) q := by
  refine congrArg (· / Z g q) (start_congr fun a => walk_congr g N hq (fun u r h₀ _ => ?_) a)
  rw [walk_nil,stop_leg g h₀,mul_assoc]

theorem pre_beat (hq : 0 ≤ q) : pre g σ N [w] τ X q =
    mass g σ N (fun u r => X r * ∑ y, w y * beat g τ u y r) q := by
  refine congrArg (· / Z g q) (start_congr fun a => walk_congr g N hq (fun u r h₀ _ => ?_) a)
  rw [mul_assoc,← hop_stop g h₀]
  rfl

theorem measurable_tail (R : List (I → ℝ≥0∞)) (τ : I → ℝ≥0∞) (hX : Measurable X) (u : I) :
    Measurable (walk g R (stop g τ fun s => X s * Z g s) u) :=
  measurable_walk g R (measurable_stop g τ (measurable_end g hX)) u

private theorem tail_scale (c : ℝ≥0∞) (u : I) (r : I → ℝ) :
    walk g R (stop g τ fun s => c * Z g s) u r = c * walk g R (stop g τ (Z g)) u r := by
  rw [← congrFun (walk_scale g R (measurable_stop g τ (measurable_Z g)) c u) r]
  exact congrArg (fun Φ => walk g R Φ u r) (funext fun v => hop_scale g τ (fun _ => measurable_Z g) c v)

private theorem tail_add (hX : Measurable X) (Y : Reading I) (u : I) (r : I → ℝ) :
    walk g R (stop g τ fun s => (X s + Y s) * Z g s) u r =
      walk g R (stop g τ fun s => X s * Z g s) u r + walk g R (stop g τ fun s => Y s * Z g s) u r := by
  have hx := measurable_end g hX
  rw [← congrFun (walk_add g R (measurable_stop g τ hx) _ u) r]
  refine congrArg (fun Φ => walk g R Φ u r) (funext fun v => ?_)
  refine Eq.trans ?_ (hop_add g τ (fun _ => hx) (fun _ s => Y s * Z g s) v)
  simp only [stop,add_mul]

private theorem tail_mono (hr : 0 ≤ r) {F H : Reading I} (h : ∀ s, 0 ≤ s → s ≤ r → F s ≤ H s) (u : I) :
    walk g R (stop g τ fun s => F s * Z g s) u r ≤ walk g R (stop g τ fun s => H s * Z g s) u r :=
  walk_mono g R hr (fun v _ h₀ h₁ => hop_mono g le_rfl h₀
    (fun _ s hs ht => mul_le_mul_left (h s hs (ht.trans h₁)) _) v) u

private theorem after (hq : 0 ≤ q) (ψ : I → ℝ≥0∞) :
    start σ (walk g N fun u r => walk g R (stop g τ fun s => lag ψ r s * Z g s) u r) q / Z g q =
      ((List.permutations'Aux ψ R).map fun m => load g σ (N ++ m) τ q).sum := by
  have h (a : I) : walk g N (fun u r => walk g R (stop g τ fun s => lag ψ r s * Z g s) u r) a q =
      ((List.permutations'Aux ψ R).map fun m => walk g (N ++ m) (stop g τ (Z g)) a q).sum := by
    rw [walk_congr g N hq fun u r h₀ _ => chain_lag g ψ R τ (measurable_Z g) u h₀]
    simp only [walk_append]
    have hs : ∀ L : List (List (I → ℝ≥0∞)), ∀ a, walk g N (fun u r =>
        (L.map fun m => walk g m (stop g τ (Z g)) u r).sum) a q =
          (L.map fun m => walk g N (walk g m (stop g τ (Z g))) a q).sum := by
      intro L a
      induction L with
      | nil =>
        have h := congrFun (walk_scale g N (Φ := fun _ _ => 0) (fun _ => measurable_const) 0 a) q
        simpa only [zero_mul,List.map_nil,List.sum_nil] using h
      | cons m L ih =>
        simp only [List.map_cons,List.sum_cons]
        rw [← ih]
        exact congrFun (walk_add g N (fun u =>
          measurable_walk g m (measurable_stop g τ (measurable_Z g)) u) _ a) q
    exact hs _ a
  have hl : ∀ L : List (List (I → ℝ≥0∞)), (∑ a, σ a * (L.map fun m =>
      walk g (N ++ m) (stop g τ (Z g)) a q).sum) / Z g q =
        (L.map fun m => load g σ (N ++ m) τ q).sum := by
    intro L
    induction L with
    | nil => simp
    | cons m L ih =>
      simp only [List.map_cons,List.sum_cons,mul_add,Finset.sum_add_distrib,ENNReal.add_div,ih]
      rw [load_walk g hq]
      rfl
  simp only [start,h]
  exact hl _

/-- The prefix reading is at most the final reading and one more mark after the prefix. -/
theorem pre_le (hq : 0 ≤ q) (ψ : I → ℝ≥0∞) (α : ℝ≥0∞) :
    pre g σ N R τ (fun r => gap (lag ψ q r) α) q ≤
      final g σ (N ++ R) τ (fun r => gap (lag ψ q r) α) q +
        ((List.permutations'Aux ψ R).map fun m => load g σ (N ++ m) τ q).sum := by
  have hX : Measurable fun r => gap (lag ψ q r) α := measurable_gap (measurable_lag ψ q) α
  rw [← after g hq,final,pre,← ENNReal.add_div]
  refine ENNReal.div_le_div_right ?_ _
  rw [start,start,start,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← mul_add,walk_append,← congrFun (walk_add g N (measurable_tail g R τ hX) _ a) q]
  refine mul_le_mul_right (walk_mono g N hq (fun u r h₀ h₁ => ?_) a) _
  rw [← tail_scale,← tail_add g hX]
  refine tail_mono g h₀ (fun s hs ht => ?_) u
  rw [lag_add ψ h₁ ht]
  exact gap_drop _ _ _

/-- The final reading is at most the prefix reading and one more mark after the prefix. -/
theorem final_pre (hq : 0 ≤ q) (ψ : I → ℝ≥0∞) (α : ℝ≥0∞) :
    final g σ (N ++ R) τ (fun r => gap (lag ψ q r) α) q ≤
      pre g σ N R τ (fun r => gap (lag ψ q r) α) q +
        ((List.permutations'Aux ψ R).map fun m => load g σ (N ++ m) τ q).sum := by
  have hX : Measurable fun r => gap (lag ψ q r) α := measurable_gap (measurable_lag ψ q) α
  rw [← after g hq,final,pre,← ENNReal.add_div]
  refine ENNReal.div_le_div_right ?_ _
  rw [start,start,start,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  have hm (u : I) : Measurable fun r => gap (lag ψ q r) α * walk g R (stop g τ (Z g)) u r :=
    hX.mul (measurable_walk g R (measurable_stop g τ (measurable_Z g)) u)
  rw [← mul_add,walk_append,← congrFun (walk_add g N hm _ a) q]
  refine mul_le_mul_right (walk_mono g N hq (fun u r h₀ h₁ => ?_) a) _
  rw [← tail_scale,← tail_add g measurable_const]
  refine tail_mono g h₀ (fun s hs ht => ?_) u
  rw [lag_add ψ h₁ ht]
  exact gap_grow _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
end
