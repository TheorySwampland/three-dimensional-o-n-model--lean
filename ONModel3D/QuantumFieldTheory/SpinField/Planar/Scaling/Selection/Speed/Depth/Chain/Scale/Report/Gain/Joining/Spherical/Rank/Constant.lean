module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Rank.Split

/-! Full-rank constancy and the lower bounds for both complementary projections force the exact sector dimension. The same labels work at the base and nearby. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open Stress.Shear.Positive (vacuum)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

namespace Rank

open Filter Network.Flow
open Network.Flow.Cut (Combination probe synth synth_apply weighted)
open scoped Topology Classical


variable {I : Type*} {l : Filter I} {k : I → Kernel 2} {δ : I → ℝ}
    {P : I → FieldLaw 2} {m : ℕ} {M p d D : ℝ}


variable {U V : Submodule ℝ (Hall K Δ)} [FiniteDimensional ℝ V] [FiniteDimensional ℝ U]
    {A B : ∀ i, Hall (k i) (δ i) →L[ℝ] Hall (k i) (δ i)}

omit [FiniteDimensional ℝ U] in
theorem Reach.mono {x : Fin m → Combination} {L : ℝ} (h : Reach U x M)
    (hl : M ≤ L) : Reach U x L := by
  refine ⟨fun y => (h.bound y).trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _)),fun z => ?_⟩
  obtain ⟨y,hy,hz⟩ := h.onto z
  exact ⟨y,hy,hz.trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _))⟩

theorem constant (u : Motion l P k δ Q K Δ) (ha : Limit l U A) (hb : Limit l V B)
    (h : U ≤ V) :
    ∃ (x : Fin (size U) → Combination) (L : ℝ), 1 ≤ L ∧ Nonempty (Chart U x L) ∧
      ∀ᶠ i in l, ∀ S T : Submodule ℝ (Hall (k i) (δ i)),
        ∀ [FiniteDimensional ℝ S] [FiniteDimensional ℝ T],
          S ≤ T → A i = S.starProjection → B i = T.starProjection → size T = size V →
            size S = size U ∧ Nonempty (Chart S x L) := by
  let _ : FiniteDimensional ℝ (V ⊓ Uᗮ : Submodule ℝ (Hall K Δ)) :=
    Submodule.finiteDimensional_of_le (S₂ := V) inf_le_left
  obtain ⟨x,hx⟩ := normal U
  obtain ⟨y,hy⟩ := normal (V ⊓ Uᗮ)
  obtain ⟨L,hL,hL'⟩ := hx.reach
  obtain ⟨M,_,hM⟩ := transfer u ha hx
  obtain ⟨N,_,hN⟩ := transfer u (ha.difference hb h) hy
  refine ⟨x,max L M,hL.trans (le_max_left _ _),
    (hL'.mono (le_max_left _ _)).chart rfl,?_⟩
  filter_upwards [hM,hN] with i hm hn S T hS hT hi hs ht hr
  let _ : FiniteDimensional ℝ (T ⊓ Sᗮ : Submodule ℝ (Hall (k i) (δ i))) :=
    Submodule.finiteDimensional_of_le (S₂ := T) inf_le_left
  have hm' := hm S hs
  have hn' := hn (T ⊓ Sᗮ) (by rw [Rank.difference hi,hs,ht])
  have he : size S = size U := by
    rw [add_size hi,add_size h] at hr
    have := hm'.rank
    have := hn'.rank
    omega
  exact ⟨he,(hm'.mono (le_max_right _ _)).chart he⟩

end Rank

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
