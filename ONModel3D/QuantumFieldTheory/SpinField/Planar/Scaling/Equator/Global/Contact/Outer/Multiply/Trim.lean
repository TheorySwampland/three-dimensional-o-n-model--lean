module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Cyclic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Cut

/-! A high-digit projection that fixes the vacuum after taking the
ultraproduct can be removed from both matrix elements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

open Filter ContinuousLinearMap Loop.Time.Light.Recover
open scoped InnerProductSpace Topology

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable {V : H →ₗᵢ[ℂ] E} {M : VonNeumannAlgebra H} {Y X T : E →L[ℂ] E}

variable {Ω : H} {A : VonNeumannAlgebra H} {Q : E →L[ℂ] E}

theorem fixed_of_cyclic (hcyc : Dense {y : H | ∃ S : H →L[ℂ] H, S ∈ A ∧ y = S Ω})
    (hc : pullback V (star (Q - 1) * (Q - 1)) ∈ A.commutant)
    (hv : Q (V Ω) = V Ω) : ∀ x : H, Q (V x) = V x := by
  have hΩ : (Q - 1) (V Ω) = 0 := sub_eq_zero.mpr hv
  have h := tendsto_of_cyclic (V := V) (l := atTop (α := ℕ)) (Z := fun _ => Q - 1)
    (C := ‖Q - 1‖) hcyc (fun _ => le_rfl) (fun _ => hc)
    (by simp only [hΩ]; exact tendsto_const_nhds)
  intro x
  exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds (h x))

theorem Local.of_trim (hq : IsSelfAdjoint Q) (hx : Q * X * Q = Q * T)
    (hv : ∀ x : H, Q (V x) = V x) (hy : Commute Q Y)
    (ht : Local V M Y T) : Local V M Y X := by
  have hadj : adjoint Q = Q := hq
  have he (x : H) (z : E) (hz : Q z = z) : ⟪V x,X z⟫_ℂ = ⟪V x,T z⟫_ℂ := by
    calc
      _ = ⟪V x,(Q * X * Q) z⟫_ℂ := by
        rw [mul_apply_eq_comp,mul_apply_eq_comp,hz,← adjoint_inner_left Q,hadj,hv]
      _ = _ := by rw [hx,mul_apply_eq_comp,← adjoint_inner_left Q,hadj,hv]
  have h : pullback V X = pullback V T := by
    apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro x
    rw [pullback_inner,pullback_inner]
    exact he x _ (hv y)
  refine ⟨h.symm ▸ ht.mem,?_⟩
  rw [h,← ht.product]
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  rw [pullback_inner,pullback_inner,mul_apply_eq_comp,mul_apply_eq_comp]
  exact he x _ (by rw [← mul_apply_eq_comp,hy.eq,mul_apply_eq_comp,hv])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
