module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Final

/-! The load of a marked chain is linear in each of its weights: the start weight, every mark, and the terminal weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order

open MeasureTheory
open Bridge Bridge.Chain
open scoped ENNReal
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Bridge.Graph I E)
  {σ τ w : I → ℝ≥0∞} {q r : I → ℝ} {Φ : I → Reading I} {X : Reading I}
  {A B l : List (I → ℝ≥0∞)}

theorem hop_single (w : I → ℝ≥0∞) (Φ : I → Reading I) (u : I) (r : I → ℝ) :
    hop g w Φ u r = ∑ y, w y * hop g (Pi.single y 1) Φ u r := by
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [hop,Finset.sum_eq_single_of_mem y (Finset.mem_univ y) fun z _ hz => by
    rw [Pi.single_eq_of_ne hz,zero_mul],Pi.single_eq_same,one_mul]

/-- The total of any next stage is linear in the mark between A and B. -/
theorem mass_middle (hΦ : ∀ u, Measurable (Φ u)) (w : I → ℝ≥0∞) : mass g σ (A ++ w :: B) Φ q =
    ∑ y, w y * mass g σ (A ++ Pi.single y 1 :: B) Φ q := by
  have hm (v : I) : Measurable (walk g B (fun u r => Φ u r * Z g r) v) :=
    measurable_walk g B (measurable_stage g hΦ) v
  have h (a : I) : walk g (A ++ w :: B) (fun u r => Φ u r * Z g r) a q =
      ∑ y, w y * walk g (A ++ Pi.single y 1 :: B) (fun u r => Φ u r * Z g r) a q := by
    simp only [walk_append,walk_cons]
    rw [show hop g w (walk g B fun u r => Φ u r * Z g r) = fun u r => ∑ y, w y *
      hop g (Pi.single y 1) (walk g B fun u r => Φ u r * Z g r) u r from
        funext fun u => funext fun r => hop_single g w _ u r,
      walk_sum g A Finset.univ fun y u => (measurable_hop g _ hm u).const_mul _]
    exact Finset.sum_congr rfl fun y _ => congrFun (walk_scale g A (measurable_hop g _ hm) _ a) q
  simp only [mass,start,h,Finset.mul_sum,ENNReal.div_eq_inv_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun a _ => by ring

/-- The load is linear in the mark between A and B. -/
theorem load_middle (w : I → ℝ≥0∞) : load g σ (A ++ w :: B) τ q =
    ∑ y, w y * load g σ (A ++ Pi.single y 1 :: B) τ q := mass_middle g (measurable_leg g τ) w

/-- The final total is additive in the first mark. -/
theorem final_first (v w : I → ℝ≥0∞) : final g σ ((fun y => v y + w y) :: B) τ X q =
    final g σ (v :: B) τ X q + final g σ (w :: B) τ X q := by
  have h (a : I) : walk g ((fun y => v y + w y) :: B) (stop g τ fun s => X s * Z g s) a q =
      walk g (v :: B) (stop g τ fun s => X s * Z g s) a q +
        walk g (w :: B) (stop g τ fun s => X s * Z g s) a q := by
    simp only [walk_cons,hop,add_mul,Finset.sum_add_distrib]
  simp only [final,start,h,mul_add,Finset.sum_add_distrib,ENNReal.add_div]

/-- The load is linear in the start weight. -/
theorem mass_start (σ : I → ℝ≥0∞) : mass g σ l Φ q = ∑ a, σ a * mass g (Pi.single a 1) l Φ q := by
  have h (a : I) : mass g (Pi.single a 1) l Φ q = walk g l (fun u r => Φ u r * Z g r) a q / Z g q := by
    rw [mass,start,Finset.sum_eq_single_of_mem a (Finset.mem_univ a) fun z _ hz => by
      rw [Pi.single_eq_of_ne hz,zero_mul],Pi.single_eq_same,one_mul]
  simp only [h]
  simp only [mass,start,ENNReal.div_eq_inv_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => mul_left_comm ..

theorem leg_single (τ : I → ℝ≥0∞) (u : I) (r : I → ℝ) :
    leg g τ u r = ∑ b, τ b * leg g (Pi.single b 1) u r := by
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [leg,Finset.sum_eq_single_of_mem b (Finset.mem_univ b) fun z _ hz => by
    rw [Pi.single_eq_of_ne hz,zero_mul],Pi.single_eq_same,one_mul]

/-- The load is linear in the terminal weight. -/
theorem load_end (τ : I → ℝ≥0∞) : load g σ l τ q = ∑ b, τ b * load g σ l (Pi.single b 1) q := by
  have h : leg g τ = fun u r => ∑ b, τ b * leg g (Pi.single b 1) u r :=
    funext fun u => funext fun r => leg_single g τ u r
  rw [load,h,mass_sum g _ fun b u => (measurable_leg g _ u).const_mul _]
  exact Finset.sum_congr rfl fun b _ => mass_scale g (measurable_leg g _) _

theorem beat_single (τ : I → ℝ≥0∞) (u y : I) (r : I → ℝ) :
    beat g τ u y r = ∑ b, τ b * beat g (Pi.single b 1) u y r := by
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [beat,Finset.sum_eq_single_of_mem b (Finset.mem_univ b) fun z _ hz => by
    rw [Pi.single_eq_of_ne hz,zero_mul],Pi.single_eq_same,one_mul]

theorem final_start (σ : I → ℝ≥0∞) :
    final g σ l τ X q = ∑ a, σ a * final g (Pi.single a 1) l τ X q := by
  have h (a : I) : final g (Pi.single a 1) l τ X q =
      walk g l (stop g τ fun s => X s * Z g s) a q / Z g q := by
    rw [final,start,Finset.sum_eq_single_of_mem a (Finset.mem_univ a) fun z _ hz => by
      rw [Pi.single_eq_of_ne hz,zero_mul],Pi.single_eq_same,one_mul]
  simp only [h]
  simp only [final,start,ENNReal.div_eq_inv_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => mul_left_comm ..

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
end
