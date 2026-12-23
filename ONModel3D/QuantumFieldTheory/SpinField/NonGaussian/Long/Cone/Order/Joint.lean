module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Thin
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Pairing

/-! Joint readings of clocks as real integrals over the bridges. The unordered product of clocks is the sum of the ordered readings over all orders of the marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order

open MeasureTheory Filter
open Bridge Bridge.Chain Bridge.Chain.Marks
open Height.Wave (Space)
open State (Window)
open scoped ENNReal Topology

theorem final_law {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Bridge.Graph I E)
    {σ τ : I → ℝ≥0∞} {q : I → ℝ} {X : Reading I} (hX : Measurable X) :
    final g σ [] τ X q = ∑ a, σ a * ∑ b, τ b * ∫⁻ t, X (t 0) ∂Marked.law g q a b := by
  have h (a : I) : walk g [] (stop g τ fun s => X s * Z g s) a q / Z g q =
      ∑ b, τ b * ∫⁻ t, X (t 0) ∂Marked.law g q a b := by
    rw [walk_nil,stop,hop,ENNReal.div_eq_inv_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hb := bare_act g hX q a b
    rw [show (fun s => X s * Z g s) = Z g * X from funext fun s => mul_comm ..,hb,
      Marked.law_total g q a b hX,mul_left_comm,← mul_assoc (Z g q)⁻¹,
      ENNReal.inv_mul_cancel (Z_pos g q).ne' (Z_top g q),one_mul]
  rw [final,start,ENNReal.div_eq_inv_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← h,mul_left_comm,ENNReal.div_eq_inv_mul]

namespace Medium
variable (M : Medium) {f h φ : Space → ℝ} {l : List (Space → ℝ)} {r : M.I → ℝ} {ρ : ℝ}

/-- The clock of a window between the initial radii and r. -/
def spent (φ : Space → ℝ) (r : M.I → ℝ) : ℝ :=
  (∑ y, φ (M.place y) * (M.q y - r y)) / (M.volume * M.time)

/-- The product of several clocks. -/
def clocks (l : List (Space → ℝ)) (r : M.I → ℝ) : ℝ := (l.map fun φ => M.spent φ r).prod

theorem continuous_spent (φ : Space → ℝ) : Continuous (M.spent φ) :=
  (continuous_finsetSum _ fun y _ => continuous_const.mul (continuous_const.sub
    (continuous_apply y))).div_const _

theorem continuous_clocks (l : List (Space → ℝ)) : Continuous (M.clocks l) := by
  induction l with
  | nil => exact continuous_const
  | cons φ l ih =>
    have h : M.clocks (φ :: l) = fun r => M.spent φ r * M.clocks l r := rfl
    rw [h]
    exact (M.continuous_spent φ).mul ih

theorem spent_nonneg (hφ : ∀ x, 0 ≤ φ x) (hr : r ≤ M.q) : 0 ≤ M.spent φ r :=
  div_nonneg (Finset.sum_nonneg fun y _ => mul_nonneg (hφ _) (sub_nonneg.mpr (hr y)))
    (mul_nonneg M.volume_pos.le M.time_pos.le)

theorem clocks_nonneg (hl : ∀ φ ∈ l, ∀ x, 0 ≤ φ x) (hr : r ≤ M.q) : 0 ≤ M.clocks l r :=
  List.prod_nonneg fun t ht => by
    obtain ⟨φ,hφ,rfl⟩ := List.mem_map.mp ht
    exact M.spent_nonneg (hl φ hφ) hr

theorem lag_spent (hφ : ∀ x, 0 ≤ φ x) (hr : r ≤ M.q) :
    lag (M.mark φ) M.q r = ENNReal.ofReal (M.spent φ r) := by
  have hm : 0 < M.volume * M.time := mul_pos M.volume_pos M.time_pos
  rw [spent,Finset.sum_div,ENNReal.ofReal_sum_of_nonneg fun y _ =>
    div_nonneg (mul_nonneg (hφ _) (sub_nonneg.mpr (hr y))) hm.le]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [mark,← ENNReal.ofReal_mul (div_nonneg (hφ _) hm.le)]
  congr 1
  ring

theorem tally_clocks (hl : ∀ φ ∈ l, ∀ x, 0 ≤ φ x) (hr : r ≤ M.q) :
    tally (l.map M.mark) M.q r = ENNReal.ofReal (M.clocks l r) := by
  induction l with
  | nil => simp [tally,clocks]
  | cons φ l ih =>
    have ih' := ih fun ψ hψ => hl ψ (List.mem_cons_of_mem _ hψ)
    have hφ := hl φ List.mem_cons_self
    simp only [tally,clocks,List.map_cons,List.prod_cons] at ih' ⊢
    rw [ih',M.lag_spent hφ hr,← ENNReal.ofReal_mul (M.spent_nonneg hφ hr)]

/-- A joint reading of clocks between two real site weights. -/
def joint (s : M.I → ℝ) (l : List (Space → ℝ)) (t : M.I → ℝ) : ℝ :=
  ∑ a, s a * ∑ b, t b * ∫ p, M.clocks l (p 0) ∂Marked.law M.graph M.q a b

theorem law_nonneg (hl : ∀ φ ∈ l, ∀ x, 0 ≤ φ x) (a b : M.I) :
    0 ≤ ∫ p, M.clocks l (p 0) ∂Marked.law M.graph M.q a b :=
  integral_nonneg_of_ae ((Marked.law_bound M.graph a b M.nonneg).mono fun _ hp =>
    M.clocks_nonneg hl hp.2)

theorem joint_nonneg {s t : M.I → ℝ} (hs : ∀ a, 0 ≤ s a) (ht : ∀ b, 0 ≤ t b)
    (hl : ∀ φ ∈ l, ∀ x, 0 ≤ φ x) : 0 ≤ M.joint s l t :=
  Finset.sum_nonneg fun a _ => mul_nonneg (hs a) (Finset.sum_nonneg fun b _ =>
    mul_nonneg (ht b) (M.law_nonneg hl a b))

/-- The unordered product of clocks is the sum of all ordered readings. -/
theorem joint_orders {s t : M.I → ℝ} (hs : ∀ a, 0 ≤ s a) (ht : ∀ b, 0 ≤ t b)
    (hl : ∀ φ ∈ l, ∀ x, 0 ≤ φ x) : ENNReal.ofReal (M.joint s l t) =
      (l.permutations.map fun m => load M.graph (fun a => ENNReal.ofReal (s a)) (m.map M.mark)
        (fun b => ENNReal.ofReal (t b)) M.q).sum := by
  have h := final_total M.graph (σ := fun a => ENNReal.ofReal (s a))
    (τ := fun b => ENNReal.ofReal (t b)) M.nonneg (l.map M.mark)
  rw [← List.map_permutations,List.map_map] at h
  refine Eq.trans ?_ h
  rw [final_law _ (measurable_tally _ _),joint,ENNReal.ofReal_sum_of_nonneg fun a _ =>
    mul_nonneg (hs a) (Finset.sum_nonneg fun b _ => mul_nonneg (ht b) (M.law_nonneg hl a b))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ENNReal.ofReal_mul (hs a),ENNReal.ofReal_sum_of_nonneg fun b _ =>
    mul_nonneg (ht b) (M.law_nonneg hl a b)]
  refine congrArg _ (Finset.sum_congr rfl fun b _ => ?_)
  rw [ENNReal.ofReal_mul (ht b),ofReal_integral_eq_lintegral_ofReal
    (integrable_end M.graph M.nonneg a b (M.continuous_clocks l))
    ((Marked.law_bound M.graph a b M.nonneg).mono fun _ hp => M.clocks_nonneg hl hp.2)]
  refine congrArg _ (lintegral_congr_ae ?_)
  filter_upwards [Marked.law_bound M.graph a b M.nonneg] with p hp
  exact (M.tally_clocks hl hp.2).symm

end Medium

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
end
