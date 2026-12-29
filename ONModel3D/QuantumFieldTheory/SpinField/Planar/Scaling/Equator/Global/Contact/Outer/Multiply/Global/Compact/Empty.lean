module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Supported

/-! Empty physical support leaves only a scalar operator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

open Filter Loop.Time.Light Loop.Time.Light.Recover Matrix UniqueCFT.Entropy
open scoped InnerProductSpace Topology

local notation "Bits" => UniqueCFT.Entropy.Pattern

private theorem scalar_on_empty {α : Type*} [DecidableEq α] {s D : Finset α}
    (hs : s ⊆ D) (h : s = ∅) (A : Matrix (Bits s) (Bits s) ℂ) :
    ∃ c : ℂ, Wave.onRegion hs A = c • 1 := by
  subst s
  let e : Bits (∅ : Finset α) := fun _ => false
  have he (p : Bits (∅ : Finset α)) : p = e := by
    funext i
    exact (Finset.notMem_empty i.val i.property).elim
  let c := A e e
  have hA : A = c • 1 := by
    ext p q
    rw [he p,he q]
    simp [c,Matrix.smul_apply]
  refine ⟨c,?_⟩
  calc
    Wave.onRegion hs A = Wave.onRegion hs (c • 1) := congrArg (Wave.onRegion hs) hA
    _ = c • Wave.onRegion hs 1 := by
      unfold Wave.onRegion
      rw [← map_smul]
      congr 1
      ext p q
      simp only [of_apply,Matrix.smul_apply,smul_eq_mul,mul_assoc]
    _ = c • 1 := by rw [onRegion_one]

variable {V : Ultrafilter Index} {t : ℕ → ℝ}
    {X Y : Ultra.Space V Wave.Layer →L[ℂ] Ultra.Space V Wave.Layer}

set_option maxHeartbeats 650000 in
theorem Supported.scalar_of_empty (hx : Supported V t ∅ X) :
    ∃ c : ℂ, X = c • 1 := by
  obtain ⟨P,_,⟨F,hF,rfl⟩,hP⟩ := hx
  let d (p : Index) := ⟪Wave.state.val p,F.val p (Wave.state.val p)⟫_ℂ
  let c := ⟪Ultra.vector V Wave.state,Ultra.operator V F (Ultra.vector V Wave.state)⟫_ℂ
  have hd : Tendsto d V (𝓝 c) := Ultra.matrix_element V F Wave.state Wave.state
  have hscalar : ∀ᶠ p in V, F.val p = d p • 1 := by
    filter_upwards [hF,hP] with p hp hpos
    have hempty : P p.1 p.2.1 = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun x hx => hpos x hx
    have hb : P.bits p = ∅ := by simp [Patch.bits,hempty]
    obtain ⟨hs,A,hA⟩ := hp
    obtain ⟨k,hk⟩ := scalar_on_empty hs hb A
    have hval : F.val p = k • 1 := hA.trans hk
    have hnorm : ‖Wave.state.val p‖ = 1 := Wave.norm_full _ _
    have hdp : d p = k := by
      dsimp only [d]
      rw [hval,smul_apply,one_apply_eq_self,inner_smul_right,inner_self_eq_norm_sq_to_K,hnorm]
      simp
    exact hdp.symm ▸ hval
  refine ⟨c,Ultra.operator_ext V fun x => ?_⟩
  rw [Ultra.operator_vector,smul_apply,one_apply_eq_self,← map_smul,← sub_eq_zero,← map_sub,
    ← norm_eq_zero]
  have hzero : Tendsto (fun p => ‖d p-c‖*‖x.val p‖) V (𝓝 0) := by
    simpa only [sub_self,norm_zero,zero_mul] using
      ((hd.sub (tendsto_const_nhds (x := c))).norm.mul (Ultra.norm_vector V x))
  refine tendsto_nhds_unique (Ultra.norm_vector V _) (squeeze_zero' (.of_forall fun _ =>
    norm_nonneg _) ?_ hzero)
  filter_upwards [hscalar] with p hp
  change ‖F.val p (x.val p) - c • x.val p‖ ≤ ‖d p-c‖*‖x.val p‖
  rw [hp,smul_apply,one_apply_eq_self,← sub_smul,norm_smul]

theorem Supported.local_of_empty {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {S : H →ₗᵢ[ℂ] Ultra.Space V Wave.Layer}
    {M : VonNeumannAlgebra H} (hx : Supported V t ∅ X) : Local S M Y X := by
  obtain ⟨c,rfl⟩ := hx.scalar_of_empty
  have hone : pullback S (1 : Ultra.Space V Wave.Layer →L[ℂ] Ultra.Space V Wave.Layer) = 1 := by
    apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro x
    rw [pullback_inner,one_apply_eq_self,one_apply_eq_self]
    exact S.inner_map_map x y
  have hscale (A : Ultra.Space V Wave.Layer →L[ℂ] Ultra.Space V Wave.Layer) :
      pullback S (c • A) = c • pullback S A := by
    ext y
    simp [pullback]
  refine ⟨?_,?_⟩
  · rw [hscale,hone]
    exact M.smul_mem M.one_mem c
  · rw [smul_mul_assoc,one_mul,hscale,hscale,hone,smul_mul_assoc,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
