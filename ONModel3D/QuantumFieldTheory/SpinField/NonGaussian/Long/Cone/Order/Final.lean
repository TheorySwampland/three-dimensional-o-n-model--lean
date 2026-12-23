module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Total

/-! Functions of the final radii along a marked chain. A clock is inserted at every place, one order is at most the full product of clocks, and an antitone function of the prefix radii is at most its value after the complete path. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order

open MeasureTheory
open Bridge Bridge.Chain Bridge.Chain.Marks
open scoped ENNReal
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Bridge.Graph I E)
  {σ τ φ : I → ℝ≥0∞} {q r : I → ℝ} {u : I} {Φ Ψ : I → Reading I} {X Y : Reading I}
  {l m : List (I → ℝ≥0∞)}

theorem final_mono (hq : 0 ≤ q) (h : ∀ r, 0 ≤ r → r ≤ q → X r ≤ Y r) :
    final g σ l τ X q ≤ final g σ l τ Y q :=
  ENNReal.div_le_div_right (start_mono fun a => walk_mono g l hq (fun u _ h₀ h₁ =>
    hop_mono g le_rfl h₀ (fun _ s hs ht => mul_le_mul_left (h s hs (ht.trans h₁)) _) u) a) _

omit [DecidableEq I] in
theorem measurable_end (hX : Measurable X) : Measurable fun s => X s * Z g s :=
  hX.mul (measurable_Z g)

theorem final_add (hX : Measurable X) (Y : Reading I) :
    final g σ l τ (fun r => X r + Y r) q = final g σ l τ X q + final g σ l τ Y q := by
  have hx := measurable_end g hX
  have h (a : I) : walk g l (stop g τ fun s => (X s + Y s) * Z g s) a q =
      walk g l (stop g τ fun s => X s * Z g s) a q +
        walk g l (stop g τ fun s => Y s * Z g s) a q := by
    rw [← congrFun (walk_add g l (fun u => measurable_stop g τ hx u) _ a) q]
    refine congrArg (fun Φ => walk g l Φ a q) (funext fun u => ?_)
    refine Eq.trans ?_ (hop_add g τ (fun _ => hx) (fun _ s => Y s * Z g s) u)
    simp only [stop,add_mul]
  simp only [final,start,h,mul_add,Finset.sum_add_distrib,ENNReal.add_div]

theorem final_scale (hX : Measurable X) (c : ℝ≥0∞) :
    final g σ l τ (fun r => c * X r) q = c * final g σ l τ X q := by
  have hx := measurable_end g hX
  have h (a : I) : walk g l (stop g τ fun s => c * X s * Z g s) a q =
      c * walk g l (stop g τ fun s => X s * Z g s) a q := by
    rw [← congrFun (walk_scale g l (fun u => measurable_stop g τ hx u) c a) q]
    refine congrArg (fun Φ => walk g l Φ a q) (funext fun u => ?_)
    refine Eq.trans ?_ (hop_scale g τ (fun _ => hx) c u)
    simp only [stop,mul_assoc]
  simp only [final,start,h,mul_left_comm _ c,← Finset.mul_sum,mul_div_assoc]

omit [DecidableEq I] in
private theorem list_total {K : Type*} (L : List K) (c : ℝ≥0∞) (α : I → ℝ≥0∞) (f : K → I → ℝ≥0∞) :
    (∑ a, α a * (L.map fun k => f k a).sum) / c = (L.map fun k => (∑ a, α a * f k a) / c).sum := by
  induction L with
  | nil => simp
  | cons k L ih =>
    simp only [List.map_cons,List.sum_cons,mul_add,Finset.sum_add_distrib,ENNReal.add_div,ih]

/-- One more clock is inserted at every place of the chain. -/
theorem final_lag (hq : 0 ≤ q) (φ : I → ℝ≥0∞) (hX : Measurable X) :
    final g σ l τ (fun s => lag φ q s * X s) q =
      ((List.permutations'Aux φ l).map fun m => final g σ m τ X q).sum := by
  simp only [final,start,mul_assoc]
  rw [← list_total]
  refine congrArg (· / _) (Finset.sum_congr rfl fun a _ => congrArg _ ?_)
  exact chain_lag g φ l τ (hX.mul (measurable_Z g)) a hq

/-- Several clocks give every order of their marks. -/
theorem final_tally (hq : 0 ≤ q) (l : List (I → ℝ≥0∞)) (hX : Measurable X) :
    final g σ [] τ (fun s => tally l q s * X s) q =
      (l.permutations.map fun m => final g σ m τ X q).sum := by
  simp only [final,start,mul_assoc]
  rw [← list_total]
  refine congrArg (· / _) (Finset.sum_congr rfl fun a _ => congrArg _ ?_)
  exact stop_permutations g l τ (hX.mul (measurable_Z g)) a hq

/-- One order of the marks is at most the product of their clocks. -/
theorem final_order (hq : 0 ≤ q) (l : List (I → ℝ≥0∞)) (hX : Measurable X) :
    final g σ l τ X q ≤ final g σ [] τ (fun s => tally l q s * X s) q := by
  rw [final_tally g hq l hX]
  exact List.single_le_sum (fun _ _ => zero_le) _
    (List.mem_map_of_mem (List.mem_permutations.mpr (List.Perm.refl l)))

/-- One more clock of the prefix is inserted before its last mark. -/
theorem mass_lag (hq : 0 ≤ q) (φ ψ : I → ℝ≥0∞) (hΦ : ∀ u, Measurable (Φ u)) :
    mass g σ (l ++ [φ]) (fun u r => lag ψ q r * Φ u r) q =
      ((List.permutations'Aux ψ l).map fun m => mass g σ (m ++ [φ]) Φ q).sum := by
  simp only [mass,start,mul_assoc]
  rw [← list_total]
  refine congrArg (· / _) (Finset.sum_congr rfl fun a _ => congrArg _ ?_)
  simp only [walk_append]
  exact walk_lag g ψ l φ (measurable_stage g hΦ) a hq

/-- An antitone function of the radii only grows along the rest of the path. -/
theorem mass_final (hq : 0 ≤ q) (h : ∀ r s, 0 ≤ s → s ≤ r → r ≤ q → X r ≤ X s) :
    mass g σ l (fun u r => X r * leg g τ u r) q ≤ final g σ l τ X q := by
  refine ENNReal.div_le_div_right (start_mono fun a => walk_mono g l hq (fun u r h₀ h₁ => ?_) a) _
  rw [mul_assoc,← stop_leg g h₀]
  refine (congrFun (hop_scale g τ (fun _ => measurable_Z g) (X r) u) r).symm.trans_le ?_
  exact hop_mono g le_rfl h₀ (fun _ s hs ht => mul_le_mul_left (h r s hs ht h₁) _) u

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
end
