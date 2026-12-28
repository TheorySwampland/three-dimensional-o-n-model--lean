module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Weak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Flow

/-! In dimension three the two rotation terms in the divergence row add
to exactly three stress components. This cancels the dilation term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace WardFlux.Single

open QFTInfra.CFT Insertion.Radial
open Critical.Interaction hiding radius

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ B t : ℝ}

variable {q : Fin 3 → Fin 3 → Space G Δ}

theorem action_sum (hs : ∀ i j, q i j = q j i) (hz : ∑ i, q i i = 0)
    (b j : Fin 3) : ∑ i, action q i b i j = (3:ℝ) • q j b := by
  have hp : ∑ i, (if b = j then q i i else 0) = 0 := by
    by_cases h : b = j <;> simp [h,hz]
  simp only [action, ite_true, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, hp, hs b j]
  rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat]
  abel

private theorem lin_test (f : Word → Space G Δ) {x y : Space G Δ}
    (h : ∀ a, ⟪x,f a⟫_ℝ = ⟪y,vector G Δ a⟫_ℝ) (p : Raw) :
    ⟪x,lin f p⟫_ℝ = ⟪y,lift G Δ p⟫_ℝ := by
  rw [← lin_vector,lin_combine,lin_combine]
  simp only [combine, inner_sum, real_inner_smul_right, h]

theorem WeakTensor.D₀ (h : WeakTensor G Δ q) (a b : Fin 3) (p : Raw) :
    ⟪q a b, Insertion.Radial.D₀ G Δ p⟫_ℝ = 3 * ⟪q a b,lift G Δ p⟫_ℝ := by
  rw [← real_inner_smul_left]
  refine lin_test (Word.D G Δ) (fun x => ?_) p
  rw [vector_eq_state, real_inner_smul_left]
  exact h.dilation _ x.label _ x.good a b

theorem WeakTensor.P₀ (h : WeakTensor G Δ q) (a b i : Fin 3) (p : Raw) :
    ⟪q a b, Insertion.Radial.P₀ G Δ i p⟫_ℝ = 0 := by
  have he (x : Word) : ⟪q a b, Word.P G Δ i x⟫_ℝ = ⟪(0:Space G Δ),vector G Δ x⟫_ℝ :=
    (h.primary _ x.label _ x.good a b i).trans (inner_zero_left _).symm
  exact (lin_test _ he p).trans (inner_zero_left _)

theorem WeakTensor.M₀ (h : WeakTensor G Δ q) (a b i j : Fin 3) (p : Raw) :
    ⟪q a b, Insertion.Radial.M₀ G Δ i j p⟫_ℝ =
      ⟪action q a b i j, lift G Δ p⟫_ℝ := by
  refine lin_test (Word.M G Δ i j) (fun x => ?_) p
  rw [vector_eq_state]
  exact h.rotation _ x.label _ x.good a b i j

theorem divergence_row (h : WeakTensor G Δ q)
    (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ) (hu : Transverse G Δ)
    (ht : Regular t) (he : ∀ a b, flow G Δ t (q a b) = t^3 • q a b)
    (hs : ∀ a b, q a b = q b a) (hz : ∑ i, q i i = 0)
    (b j : Fin 3) (p : Raw) :
    ⟪∑ i, raised G Δ ht.radius i (q i b), P₀ G Δ j p⟫_ℝ = 0 := by
  have hx (a b) : extend (S G Δ t) (q a b) = t^3 • q a b := he a b
  have hl (a b i) : lowered G Δ ht.radius i (q a b) = 0 := by
    apply inner_lift_ext
    intro u
    rw [lowered_adjoint hc hb hu ht, hx, real_inner_smul_left, h.P₀, mul_zero,
      inner_zero_left]
  rw [sum_inner]
  simp only [gram_first hc hb hu ht, hl, inner_zero_left, zero_add, hx,
    real_inner_smul_left, h.D₀, h.M₀, Finset.sum_sub_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.mul_sum, ← sum_inner,
    action_sum hs hz, real_inner_smul_left]
  ring

theorem divergence_zero (h : WeakTensor G Δ q)
    (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ) (hu : Transverse G Δ)
    (ht : Regular t) (he : ∀ a b, flow G Δ t (q a b) = t^3 • q a b)
    (hs : ∀ a b, q a b = q b a) (hz : ∑ i, q i i = 0) (b : Fin 3) :
    ∑ i, raised G Δ ht.radius i (q i b) = 0 := by
  let v := ∑ i, raised G Δ ht.radius i (q i b)
  have hv (j : Fin 3) (w : Space G Δ) : ⟪v, raised G Δ ht.radius j w⟫_ℝ = 0 := by
    refine (dense_lift G Δ).induction_on
      (p := fun y => ⟪v, raised G Δ ht.radius j y⟫_ℝ = 0)
      w (isClosed_eq (by fun_prop) continuous_const) (fun p => ?_)
    rw [raised_lift hc hb hu ht]
    exact divergence_row h hc hb hu ht he hs hz b j _
  change v = 0
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [show v = ∑ i, raised G Δ ht.radius i (q i b) from rfl, inner_sum]
  exact Finset.sum_eq_zero fun j _ => hv j _

private theorem raised_adjoint (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hu : Transverse G Δ) (ht : Regular t) (i : Fin 3) (p : Raw) (x : Space G Δ) :
    ⟪raised G Δ ht.radius i x, lift G Δ p⟫_ℝ = ⟪flow G Δ t x,K₀ G Δ i p⟫_ℝ := by
  refine (dense_lift G Δ).induction_on
    (p := fun z => ⟪raised G Δ ht.radius i z, lift G Δ p⟫_ℝ =
      ⟪flow G Δ t z,K₀ G Δ i p⟫_ℝ)
    x (isClosed_eq (by fun_prop) (by fun_prop)) (fun u => ?_)
  rw [raised_lift hc hb hu ht, adjoint₀ hc, lift_shrink, flow_lift hc hb ht.radius]

theorem tensor_null (h : WeakTensor G Δ q)
    (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ) (hu : Transverse G Δ)
    (ht : Regular t) (he : ∀ a b, flow G Δ t (q a b) = t^3 • q a b)
    (hs : ∀ a b, q a b = q b a) (hz : ∑ i, q i i = 0)
    {n : ℕ} (l : Fin n → Fin 2) {x : Config 2 n} (hx : Good x) (b : Fin 3) :
    ∑ i, ⟪q i b, K G Δ l x i⟫_ℝ = 0 := by
  have hd := divergence_zero h hc hb hu ht he hs hz b
  have ha := congrArg (fun v : Space G Δ => ⟪v, lift G Δ (raw (hx.word l))⟫_ℝ) hd
  rw [sum_inner, inner_zero_left] at ha
  simp only [raised_adjoint hc hb hu ht, he, real_inner_smul_left, ← Finset.mul_sum,
    K₀, lin_raw] at ha
  exact (mul_eq_zero.mp ha).resolve_left (pow_pos ht.radius.1 3).ne'

end WardFlux.Single

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
