module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Stair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Averages over the pair of the finer and the coarser letter of a
function of one of them are averages over that letter alone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier

open Finset Function MeasureTheory StatisticalMechanics NonGaussian
open Recovery.Letter (Sensor Word)
open UniqueCFT.Report (Law)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

/-- Independent letters seen through a map. -/
theorem sum_push {I Z Y : Type} [DecidableEq I] [Fintype I] [Fintype Z] [Fintype Y] (π : Z → Y) (β : I → Z → ℝ)
    (Φ : (I → Y) → ℝ) : ∑ x : I → Z, (∏ i, β i (x i))*Φ (π ∘ x) =
      ∑ y : I → Y, (∏ i, ∑ z with π z = y i, β i z)*Φ y := by
  rw [← sum_fiberwise univ (fun x : I → Z => π ∘ x)]
  refine sum_congr rfl fun y _ => ?_
  rw [prod_univ_sum,sum_mul]
  refine sum_congr (ext fun x => ?_) fun x hx => ?_
  · simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset]
    exact ⟨fun h i => congrFun h i,fun h => funext h⟩
  · rw [show π ∘ x = y from funext fun i => (mem_filter.mp (Fintype.mem_piFinset.mp hx i)).2]

variable {Z Y B : Type} [Fintype Z] [Fintype Y] [Fintype B] [Nonempty Z] [Nonempty Y] {L n : ℕ}
    {D : Sensor Z 0 L} {D' : Sensor Y 0 L} {O : Sensor B 0 L} {J : Z → B → ℝ} {J' : Y → B → ℝ}

theorem drop_push (π : Z → Y) (h : ∀ σ i b y, ∑ z with π z = y, (D.read σ i).mass z*J z b = (D'.read σ i).mass y*J' y b)
    {H : (Site → Y) → Ω → ℝ} (hH : Local n H) :
    drop D O J n (fun z => H (π ∘ z)) = drop D' O J' n H := by
  funext w σ
  have h₁ := sum_push π (fun i : ↥(box n) => odds D O J σ i.val (w i.val)) fun y => H (extend y) σ
  have h₂ (i : ↥(box n)) (y : Y) : ∑ z with π z = y, odds D O J σ i.val (w i.val) z =
      odds D' O J' σ i.val (w i.val) y := by
    simp only [odds]
    rw [← sum_div,h]
  simp only [h₂] at h₁
  refine Eq.trans (sum_congr rfl fun x _ => congrArg (_ * ·) (congrFun (hH.letters fun i hi => ?_) σ)) h₁
  simp only [comp_apply,extend,hi,dite_true]

variable {F C : Type} [Fintype F] [Fintype C] [Nonempty F] [Nonempty C] {P : Sensor F 0 L} {K : F → Law C}
    {T : C → B → ℝ}

/-- The final letter drawn from the finer letter. -/
def through (K : F → Law C) (T : C → B → ℝ) (a : F) (b : B) : ℝ := ∑ c, (K a).mass c*T c b

theorem drop_rough {H : (Site → C) → Ω → ℝ} (hH : Local n H) :
    drop (duo P K) O (fun a b => T a.2 b) n (fun z => H (Prod.snd ∘ z)) = drop (coarse P K) O T n H := by
  refine drop_push Prod.snd (fun σ i b c => ?_) hH
  change ∑ z : F × C with z.2 = c, (P.read σ i).mass z.1*(K z.1).mass z.2*T z.2 b =
    (∑ a, (P.read σ i).mass a*(K a).mass c)*T c b
  rw [sum_filter,Fintype.sum_prod_type,sum_mul]
  exact sum_congr rfl fun a _ => by simp

theorem drop_fine {H : (Site → F) → Ω → ℝ} (hH : Local n H) :
    drop (duo P K) O (fun a b => T a.2 b) n (fun z => H (Prod.fst ∘ z)) = drop P O (through K T) n H := by
  refine drop_push Prod.fst (fun σ i b a => ?_) hH
  change ∑ z : F × C with z.1 = a, (P.read σ i).mass z.1*(K z.1).mass z.2*T z.2 b =
    (P.read σ i).mass a*through K T a b
  rw [sum_filter,Fintype.sum_prod_type_right,through,mul_sum]
  exact sum_congr rfl fun c _ => by simp [mul_assoc]

omit [Nonempty C] in
/-- The final letters are drawn from the finer letters. -/
theorem under_fine (h : Under (duo P K) O fun a b => T a.2 b) (hT : ∀ c b, 0 ≤ T c b) : Under P O (through K T) := by
  have ht (c : C) : ∑ b, T c b = 1 := h.total (Classical.arbitrary F,c)
  refine ⟨fun a b => sum_nonneg fun c _ => mul_nonneg ((K a).positive c).le (hT c b),fun a => ?_,fun σ i b => ?_⟩
  · simp only [through]
    rw [sum_comm]
    simp only [← mul_sum,ht,mul_one]
    exact (K a).total
  · rw [h.read,Fintype.sum_prod_type]
    simp only [through,mul_sum,← mul_assoc]
    rfl

/-- The final letter itself. -/
theorem drop_self {O : Sensor B 0 L} [Nonempty B] {H : (Site → B) → Ω → ℝ} (hH : Local n H) :
    drop O O (fun a b => if a = b then 1 else 0) n H = H := by
  funext w σ
  have h₁ (i : Site) (b z : B) : odds O O (fun a b => if a = b then (1:ℝ) else 0) σ i b z = if z = b then 1 else 0 := by
    rw [odds]
    by_cases h : z = b
    · rw [ite_eq_left h,h,mul_one,div_self ((O.read σ i).positive b).ne']
    · rw [ite_eq_right h,mul_zero,zero_div]
  simp only [drop,h₁]
  rw [sum_eq_single ((box n).restrict w)]
  · rw [prod_eq_one fun i _ => ite_eq_left (show (box n).restrict w i = w i.val from rfl),one_mul]
    exact congrFun (hH.letters fun i hi => by simp only [extend,hi,dite_true]; rfl) σ
  · intro x _ hx
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    rw [prod_eq_zero (mem_univ i) (ite_eq_right hi),zero_mul]
  · exact fun h => absurd (mem_univ _) h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier
end
