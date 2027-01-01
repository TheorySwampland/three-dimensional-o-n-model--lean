module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Price.Projected
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Nest.Sector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Carry.Push

/-! Transfer a terminal estimate on a reducing subspace to any
larger enclosing chart. The real quarter representative itself
is transported on the full Hilbert space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Price

open UniqueCFT.Modular
open UniqueCFT.Geometry.Wedge (Motion conjugate conjugate_commutant)
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : Submodule ℂ H} {D B : VonNeumannAlgebra H} {Ω w : H} {V : Motion H}
    {r : Cyclic D Ω} {t : Cyclic D.commutant Ω}
    {u : Cyclic B Ω} {v : Cyclic B.commutant Ω}
    {F : H → ℝ} {C : ℝ}

theorem reduces (hd : Nest.Reduces r t K) (hv : V Ω = Ω)
    (hf : ∀ z ∈ K, V z ∈ K) (hg : ∀ z ∈ K, V.symm z ∈ K) :
    Nest.Reduces (cyclic_conjugate r hv rfl)
      (cyclic_conjugate t hv (conjugate_commutant ..).symm) K := by
  intro s z hz
  rw [unitary_covariant r t (show conjugate V D = _ from rfl) hv]
  exact hf _ (hd s _ (hg z hz))

theorem push [K.HasOrthogonalProjection] (hd : Nest.Reduces r t K)
    (hb : Nest.Reduces u v K) (hv : V Ω = Ω)
    (hf : ∀ z ∈ K, V z ∈ K) (hg : ∀ z ∈ K, V.symm z ∈ K)
    (hi : conjugate V D ≤ B) (h : Actual r t F w)
    (hw : ∀ z ∈ K, ‖z‖ ≤ 1 → ‖⟪w,z⟫_ℂ‖ ≤ C) :
    Projected u v K V F C := by
  refine ⟨_,Carry.push_actual u v hv hi h,fun z hz he => ?_⟩
  have hk := reduces hd hv hf hg
  let i := cyclic_conjugate r hv rfl
  let j := cyclic_conjugate t hv (conjugate_commutant ..).symm
  change ‖⟪Carry.enlarge hi i j u v (V w),z⟫_ℂ‖ ≤ C
  rw [Carry.enlarge,ContinuousLinearMap.adjoint_inner_left,← V.symm.inner_map_map,
    V.symm_apply_apply]
  exact hw _ (hg _ (Nest.sector hi hk hb hz))
    ((V.symm.norm_map _).trans_le ((Nest.contract hi i j u v z).trans he))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Price
end
