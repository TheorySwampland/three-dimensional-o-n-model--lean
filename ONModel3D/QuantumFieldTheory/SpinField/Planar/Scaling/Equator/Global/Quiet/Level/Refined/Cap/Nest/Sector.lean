module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Nest.Restriction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Reservoir.Bound

/-! Restriction respects a closed sector reducing both modular
flows. Project the cyclic core before taking the strip limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Nest

open UniqueCFT.Modular
open Cap.Row (self)
open scoped Topology Real InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {B D : VonNeumannAlgebra H} {Ω x a z : H} {Y : H →L[ℂ] H} {K : Submodule ℂ H}
    {u : Cyclic B Ω} {v : Cyclic B.commutant Ω} {r : Cyclic D Ω} {t : Cyclic D.commutant Ω}

open Set Filter
local notation "S₀" => standard u v

variable [K.HasOrthogonalProjection]

theorem Reduces.commute (h : Reduces u v K) (s : ℝ) (x : H) :
    K.starProjection (motion S₀ s x) = motion S₀ s (K.starProjection x) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (h s _ (K.starProjection_apply_mem x))
  intro w hw
  have he := Submodule.starProjection_inner_eq_zero x _ (h (-s) w hw)
  rw [← (unitary S₀ s).inner_map_map] at he
  rw [map_sub] at he
  change ⟪_,motion S₀ s (motion S₀ (-s) w)⟫_ℂ = _ at he
  rwa [← motion_add,add_neg_cancel,motion_zero] at he

theorem Reduces.project (h : Reduces u v K) (hy : Y ∈ B) :
    Bridge u v (K.starProjection (Y Ω)) (K.starProjection (Quarter.test u v (star Y) (π/2))) := by
  obtain ⟨F,hd,hc,⟨C,hC⟩,h₁,h₂⟩ := reach u v hy
  have hp : Reach (fun t => unitary S₀ t) (K.starProjection (Y Ω))
      (K.starProjection (Quarter.test u v (star Y) (π/2))) (π/2) :=
    ⟨K.starProjection ∘ F,K.starProjection.differentiable.comp_differentiableOn hd,
      K.starProjection.continuous.comp_continuousOn hc,
      ⟨C,fun z hs ht => (K.norm_starProjection_apply_le _).trans (hC z hs ht)⟩,
      fun s => (congrArg K.starProjection (h₁ s)).trans (h.commute s _),
      fun s => (congrArg K.starProjection (h₂ s)).trans (h.commute s _)⟩
  intro A ha
  exact (Reach.symmetric (U := fun t => (unitary S₀ t).toLinearIsometry)
    (half_pos Real.pi_pos) hp (Gap.reaches u v ha)).symm

theorem sector (hi : D ≤ B) (hd : Reduces r t K) (hb : Reduces u v K)
    (ha : a ∈ K) : restrict hi r t u v a ∈ K := by
  have h₀ : DenseRange (fun Y : B.toStarSubalgebra => Y.val Ω) := u
  obtain ⟨X,hX,ht⟩ := mem_closure_iff_seq_limit.mp (h₀ a)
  have hv := (K.starProjection.continuous.tendsto _).comp ht
  rw [Submodule.starProjection_eq_self_iff.mpr ha] at hv
  have hc : IsClosed (K : Set H) := by
    have he : (K : Set H) = {x | K.starProjection x = x} :=
      Set.ext fun _ => Submodule.starProjection_eq_self_iff.symm
    rw [he]
    exact isClosed_eq K.starProjection.continuous continuous_id
  refine hc.mem_of_tendsto
    (((restrict hi r t u v).continuous.tendsto _).comp hv) (.of_forall fun j => ?_)
  obtain ⟨Y,hY⟩ := hX j
  simp only [Function.comp_apply,← hY]
  exact ((hb.project (show Y.val ∈ B from Y.property)).transfer hi r t).keep hd
    (K.starProjection_apply_mem _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Nest
end
