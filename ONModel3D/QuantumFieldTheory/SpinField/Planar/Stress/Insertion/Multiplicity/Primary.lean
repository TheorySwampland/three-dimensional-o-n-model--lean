module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Multiplicity.Inversion

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial.Mirror

/-! The conformal covariance of the ordered radial kernel. Only the
one-stress slot contributes and its polarization is unrestricted. -/

open Stress.Visible.Spin
open Real Matrix

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ t : ℝ}
    {T : Family (Primary G Δ 3)} {i j : Fin 3} {n : ℕ} {z : Config 2 n}

open ScalarStressKernel WardFlux

theorem active_primary_head (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hT : Covariant (angles hc hb 3) T) (hn : ∀ a b, Neutral (T a b).val)
    (l : Fin n → Fin 2) {x : Point 2} {y : Config 2 n}
    (hd : Function.Injective (Fin.cons x y)) (A : Tensor) :
    let z : Config 2 (n+1) := Fin.cons x y
    let L : Fin (n+1) → Fin 2 ⊕ Tensor := Fin.cons (.inr A) (.inl ∘ l)
    let E := active G Δ (values T)
    (∀ (Q : Tensor) (b : Point 2) (r : ℝ), Q.transpose * Q = 1 → 0 < r →
      E (n+1) (transform Q ∘ L) (fun i => r • Q.mulVec (z i) + b) =
        r ^ (-(∑ i, dimension (fun _ => Δ) (L i))) * E (n+1) L z) ∧
    ((∀ i, z i ≠ 0) →
      E (n+1) (fun i => transform (reflection (z i)) (L i)) (inversion ∘ z) =
        (∏ i, radius (z i) ^ (2 * dimension (fun _ => Δ) (L i))) * E (n+1) L z) := by
  dsimp only
  constructor
  · intro Q b r hQ hr
    have hm : (fun i => r • Q.mulVec ((Fin.cons x y : Config 2 (n+1)) i) + b) =
        Fin.cons (r • Q.mulVec x+b) (fun i => r • Q.mulVec (y i)+b) :=
      Fin.comp_cons (fun z => r • Q.mulVec z+b) x y
    have hl : transform Q ∘ (Fin.cons (.inr A) (.inl ∘ l) : Fin (n+1) → Fin 2 ⊕ Tensor) =
        Fin.cons (.inr (Q*A*Q.transpose)) (.inl ∘ l) := by
      funext i
      cases i using Fin.cases <;> simp [transform]
    rw [hm,hl,active_cons,active_cons,evaluate_frame hc hb hT hn l hd hQ hr]
    simp only [Fin.sum_univ_succ,dimension,Fin.cons_zero,Fin.cons_succ,Function.comp_apply,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [show ((2:ℕ):ℝ) + 1 + (n:ℝ)*Δ = (n:ℝ)*Δ + 3 by push_cast; ring]
  intro hu
  have hx : x ≠ 0 := hu 0
  have hy : ∀ i, y i ≠ 0 := fun i => hu i.succ
  have hl : (fun i => transform (reflection ((Fin.cons x y : Config 2 (n+1)) i))
      ((Fin.cons (.inr A) (.inl ∘ l) : Fin (n+1) → Fin 2 ⊕ Tensor) i)) =
      Fin.cons (.inr (reflection x * A * (reflection x).transpose)) (.inl ∘ l) := by
    funext i
    cases i using Fin.cases <;> simp [transform]
  rw [hl,Fin.comp_cons,active_cons,active_cons,evaluate_inversion hc hb hT hn l hd hx hy]
  norm_num [Fin.prod_univ_succ,dimension]

theorem active_primary (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hT : Covariant (angles hc hb 3) T) (hn : ∀ a b, Neutral (T a b).val) :
    (active G Δ (values T)).IsPrimary (fun _ => Δ) := by
  intro m l w hw
  cases m with
  | zero => simp [active]
  | succ m =>
    rcases Single.placement l with ⟨p,rfl⟩ | ⟨A,p,rfl⟩ | ⟨b,A,hl⟩
    · simp [active,transform]
    · have hi : Function.Injective (Fin.cons (w 0) (Fin.tail w)) := by
        rw [Fin.cons_self_tail]
        exact hw
      have he := active_primary_head hc hb hT hn p hi A
      dsimp only at he
      rw [Fin.cons_self_tail] at he
      exact he
    · constructor
      · intro Q u r _ _
        have he : (transform Q ∘ l) b.succ = .inr (Q*A*Q.transpose) := by
          rw [Function.comp_apply,hl]
          rfl
        rw [active_tail _ he,active_tail _ hl,mul_zero]
      intro _
      have he : (fun i => transform (reflection (w i)) (l i)) b.succ =
          .inr (reflection (w b.succ) * A * (reflection (w b.succ)).transpose) := by
        dsimp only
        rw [hl]
        rfl
      rw [active_tail _ he,active_tail _ hl,mul_zero]

end Insertion.Radial.Mirror

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
