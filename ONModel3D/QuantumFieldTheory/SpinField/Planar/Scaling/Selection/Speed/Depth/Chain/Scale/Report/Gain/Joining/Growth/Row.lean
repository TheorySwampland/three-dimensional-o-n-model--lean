module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Source

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Refresh

/-! The coarse letters at one level have a product law given their past.
Each private coordinate may retain a larger finite alphabet than its readout. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth

open Finset
open Joining.Shield.Frontier (Ordered)
open UniqueCFT.Report (Law)
open scoped Classical

variable {I Ω T B : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] {K : Ordered I A Ω} {σ : Ω}

variable [Fintype T] [Fintype B] {l : ℕ} {Y : (∀ i, A i) → T → B} {H : (∀ i, A i) → T → Law B}

structure Row (K : Ordered I A Ω) (l : ℕ) (Y : (∀ i, A i) → T → B)
    (H : (∀ i, A i) → T → Law B) where
  index : T ↪ I
  level : ∀ t, K.level (index t) = l
  read : ∀ t, A (index t) → B
  letter : ∀ w t, Y w t = read t (w (index t))
  reported : ∀ σ w t (f : B → ℝ),
    (K.kernel (index t) σ w).mean (f ∘ read t) = (H w t).mean f
  prior : ∀ x y, Earlier K l x y → H x = H y

variable (a : Row K l Y H)

omit [Fintype I] [∀ i, Nonempty (A i)] [Fintype T] in
theorem Row.seen (x y : (∀ i, A i)) (he : Earlier K (l+1) x y) (a : Row K l Y H) :
    Y x = Y y := by
  funext t
  rw [a.letter x,a.letter y,he (a.index t) (by rw [a.level]; exact Nat.lt_succ_self _)]

include a in
omit [Fintype T] in
theorem product_mass (σ : Ω) (y : T → B) (S : Finset T)
    (f : (∀ i, A i) → ℝ) (hf : ∀ x z, Earlier K l x z → f x = f z) :
    (K.law σ).mean (fun w => f w * ∏ t ∈ S, if Y w t = y t then (1:ℝ) else 0) =
      (K.law σ).mean (fun w => f w * ∏ t ∈ S, (H w t).mass (y t)) := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp
  | @insert t S ht ih =>
    let F (w : (∀ i, A i)) := f w * ∏ j ∈ insert t S, if Y w j = y j then (1:ℝ) else 0
    have hF (x z : (∀ i, A i)) (he : Earlier K (l+1) x z) : F x = F z := by
      unfold F
      rw [hf x z (fun i hi => he i (by omega)),a.seen x z he]
    let g (w : (∀ i, A i)) := f w * (H w t).mass (y t)
    have hg (x z : (∀ i, A i)) (he : Earlier K l x z) : g x = g z := by
      unfold g
      rw [hf x z he,a.prior x z he]
    have he (w : (∀ i, A i)) : K.refresh σ (a.index t) F w =
        g w * ∏ j ∈ S, if Y w j = y j then (1:ℝ) else 0 := by
      let c := ∏ j ∈ S, if Y w j = y j then (1:ℝ) else 0
      let b (u : B) : ℝ := if u = y t then 1 else 0
      have h (u : A (a.index t)) : F (Function.update w (a.index t) u) =
          f w * ((b ∘ a.read t) u * c) := by
        have h₀ : Earlier K l (Function.update w (a.index t) u) w :=
          fun j hj => Function.update_of_ne (fun e => (ne_of_lt hj) ((congrArg K.level e).trans (a.level _))) ..
        unfold F
        rw [hf _ _ h₀,prod_insert ht]
        have hp : (∏ j ∈ S, if Y (Function.update w (a.index t) u) j = y j then (1:ℝ) else 0) = c := by
          refine prod_congr rfl fun j hj => ?_
          have hn := a.index.injective.ne (ne_of_mem_of_not_mem hj ht)
          rw [a.letter,a.letter w,Function.update_of_ne hn]
        rw [hp,a.letter,Function.update_self]
        rfl
      rw [Ordered.refresh,show (fun u => F (Function.update w (a.index t) u)) =
        (fun u => f w * ((b ∘ a.read t) u * c)) from funext h,Law.mean_const_mul,Law.mean_mul_const,
        a.reported]
      have hb : (H w t).mean b = (H w t).mass (y t) := by simp [b,Law.mean]
      rw [hb,← mul_assoc]
    refine (mean_refresh σ (a.level t) hF).trans ?_
    rw [funext he,ih g hg]
    simp only [g,prod_insert ht,mul_assoc]

include a in
theorem row_predict (σ : Ω) (f : (∀ i, A i) → (T → B) → ℝ)
    (hf : ∀ x z, Earlier K l x z → f x = f z) :
    (K.law σ).mean (fun w => f w (Y w)) =
      (K.law σ).mean (fun w => (Law.array (H w)).mean (f w)) := by
  have h := sum_congr (s₁ := (univ : Finset (T → B))) rfl fun y _ =>
    product_mass a σ y univ (fun w => f w y) (fun x z he => congrFun (hf x z he) y)
  refine Eq.trans ?_ (h.trans ?_)
  · simp only [Law.mean,Fintype.prod_boole,← funext_iff,mul_ite,mul_one,mul_zero]
    conv_rhs => rw [sum_comm]
    simp
  · simp only [Law.mean,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun w _ => sum_congr rfl fun y _ => ?_
    rw [mul_comm (f w y)]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth
end
