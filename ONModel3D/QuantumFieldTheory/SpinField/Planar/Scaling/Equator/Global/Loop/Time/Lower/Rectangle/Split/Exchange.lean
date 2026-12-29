module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Split.Inclusion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Split.Dual

/-! A partial isometry exchanging the two summands identifies their
representations and produces a split inclusion on the physical space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Splitting

open UniqueCFT.Entropy.PulseWord.Algebra UniqueCFT.Entropy.TypeI TopologicalSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A B P Q : VonNeumannAlgebra H} {Ω : H} {T : Carrier H →L[ℂ] Carrier H}

theorem intertwine (h : Apart A B) (ht : T ∈ (coupled h).commutant)
    (htl : star T * T = live H) (htr : T * star T = copy H) :
    ∃ e : H ≃ₗᵢ[ℂ] Product H,
      ∀ a ∈ A, ∀ b ∈ B, ∀ x, e (a (b x)) = rep a b (e x) := by
  let f := rightOut.comp (T.comp left)
  let g := leftOut.comp ((star T).comp right)
  have hl (x : H) : star T (T (left x)) = left x := by
    rw [← mul_apply_eq_comp,htl,live,block_left,one_apply_eq_self]
  have hr (y : Product H) : T (star T (right y)) = right y := by
    rw [← mul_apply_eq_comp,htr,copy,block_right,one_apply_eq_self]
  have hf (x : H) : right (f x) = T (left x) := by
    calc
      _ = copy H (T (left x)) := rfl
      _ = _ := by rw [← htr,mul_apply_eq_comp,hl]
  have hg (y : Product H) : left (g y) = star T (right y) := by
    calc
      _ = live H (star T (right y)) := rfl
      _ = _ := by rw [← htl,mul_apply_eq_comp,hr]
  have hInner (x y : H) : inner ℂ (f x) (f y) = inner ℂ x y := by
    calc
      _ = inner ℂ (right (f x)) (right (f y)) := (right_inner _ _).symm
      _ = inner ℂ (T (left x)) (T (left y)) := by rw [hf,hf]
      _ = inner ℂ (left x) (left y) := by
        rw [← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint,hl]
      _ = _ := left_inner x y
  let e : H ≃ₗᵢ[ℂ] Product H :=
    { toLinearEquiv :=
        { toLinearMap := f.toLinearMap
          invFun := g
          left_inv := fun x => by
            change leftOut (star T (right (f x))) = x
            rw [hf,hl,left_out]
          right_inv := fun y => by
            change rightOut (T (left (g y))) = y
            rw [hg,hr,right_out] }
      norm_map' := fun x => by
        change ‖f x‖ = ‖x‖
        rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (f x),norm_eq_sqrt_re_inner (𝕜 := ℂ) x,hInner] }
  refine ⟨e,fun a ha b hb x => ?_⟩
  have hc := VonNeumannAlgebra.mem_commutant_iff.mp ht _ (mem_coupled h ha hb)
  have hact := DFunLike.congr_fun hc.symm (left x)
  change T (tag a b (left x)) = tag a b (T (left x)) at hact
  rw [tag,block_left,mul_apply_eq_comp,← hf x,block_right] at hact
  change rightOut (T (left (a (b x)))) = rep a b (f x)
  exact (congrArg rightOut hact).trans (right_out _)

theorem split_of_exchange [SeparableSpace H] (hΩ : ‖Ω‖ = 1)
    (h : Apart A B) (ht : T ∈ (coupled h).commutant)
    (htl : star T * T = live H) (htr : T * star T = copy H)
    (hP : P ≤ A) (hQ : Q.commutant ≤ B) : Nonempty (Split P Q) := by
  obtain ⟨e,he⟩ := intertwine h ht htl htr
  exact nonempty_split hΩ e he hP hQ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Splitting
end
