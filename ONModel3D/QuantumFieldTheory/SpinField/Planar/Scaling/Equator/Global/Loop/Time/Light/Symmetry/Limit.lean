module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Transport

/-! # A local symmetry extracted from two-sided inner-frame motions -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry

open UniqueCFT.Geometry.Wedge (Motion conjugate)
open scoped InnerProductSpace


open Filter
open UniqueCFT.Geometry.Wedge (mem_conjugate conjugate_le)
open scoped Topology

variable {H E ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H}
    {j : E →ₗᵢ[ℂ] H} {V : Ultrafilter ι} {ξ : ι → H} {u : ι → Motion H} {r : ι → ℝ}

private theorem local_fixed (m : Magnetic Ω M j D)
    (hu : ∀ i, u i (ξ i) = ξ i) (hm : ∀ i, (u i).toLinearIsometry.toContinuousLinearMap ∈ D)
    {v : Motion H} (hv : ∀ {X Y : H →L[ℂ] H}, Local M X → Local M Y →
      Carries V ξ u X Y → v (X Ω) = Y Ω)
    {A : H →L[ℂ] H} (ha : Local M A) (had : A ∈ D) :
    v (A Ω) = A Ω := by
  apply hv ha ha
  unfold Carries Tracks
  refine tendsto_const_nhds.congr fun i => ?_
  have hd := hm i
  rw [← m.masa] at hd
  have he := DFunLike.congr_fun (VonNeumannAlgebra.mem_commutant_iff.mp hd _ had) (ξ i)
  change A (u i (ξ i)) = u i (A (ξ i)) at he
  rw [hu] at he
  rw [← he,sub_self,norm_zero]

/-- Extract one unitary from the two local models on each selected
record. A transported magnetic multiplier agrees with its original
vacuum vector, hence agrees on the whole space by separation. -/
theorem symmetry (h : Ambient Ω M) (m : Magnetic Ω M j D)
    (c : Condition Ω M V ξ) (hp : Models V ξ u M) (hn : Models V ξ u⁻¹ M)
    (hu : ∀ i, u i (ξ i) = ξ i) (hr : Tendsto r V atTop)
    (hf : ∀ i, Inside M D (r i) (u i)) (hb : ∀ i, Inside M D (r i) (u i)⁻¹)
    (hm : ∀ i, (u i).toLinearIsometry.toContinuousLinearMap ∈ D) :
    ∃ v ∈ stabilizer M j, ∀ {X Y : H →L[ℂ] H}, Local M X → Local M Y →
      Carries V ξ u X Y → v (X Ω) = Y Ω := by
  obtain ⟨v,hv⟩ := implement h c hp hn
  have hl (C : Set ℂ) (ho : IsOpen C) : conjugate v (M C) ≤ M C :=
    conjugate_of_tests h.generated v (preserves_tests h c hp hn hu hr hf v hv) C ho
  have hi : ∀ i, (u⁻¹) i (ξ i) = ξ i := fun i =>
    (u i).symm_apply_eq.mpr (hu i).symm
  have hv' {X Y : H →L[ℂ] H} (hx : Local M X) (hy : Local M Y)
      (hk : Carries V ξ u⁻¹ X Y) : v.symm (X Ω) = Y Ω := by
    have hh := hk.inv
    rw [inv_inv] at hh
    exact v.symm_apply_eq.mpr (hv hy hx hh).symm
  have hs (C : Set ℂ) (ho : IsOpen C) : conjugate v (M C) = M C := by
    refine le_antisymm (hl C ho) ?_
    have hp' : Models V ξ u⁻¹⁻¹ M := by rwa [inv_inv]
    have hr' : conjugate v⁻¹ (M C) ≤ M C :=
      conjugate_of_tests h.generated v⁻¹
        (preserves_tests h c hn hp' hi hr hb v.symm hv') C ho
    simpa only [inv_inv] using conjugate_le.mp hr'
  have hΩ : v Ω = Ω := local_fixed m hu hm hv (Local.one M) (one_mem D)
  refine ⟨v,mem_stabilizer.mpr ⟨m.of_unitary ?_ hΩ,hs⟩,hv⟩
  rw [← m.masa]
  apply m.localize
  intro C ho hc A ha had
  have hvA : v.conjStarAlgEquiv A ∈ M C := by
    apply hl C ho
    apply mem_conjugate.mpr
    rwa [StarAlgEquiv.symm_apply_apply]
  have he : v.conjStarAlgEquiv A = A := by
    apply h.separating ho hc hvA ha
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
      show v.symm Ω = Ω from v.symm_apply_eq.mpr hΩ.symm]
    exact local_fixed m hu hm hv ⟨C,ho,hc,ha⟩ had
  refine ContinuousLinearMap.ext fun x => ?_
  change v (A x) = A (v x)
  have eq := DFunLike.congr_fun he (v x)
  rwa [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,v.symm_apply_apply] at eq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry
end
