module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Tensor

/-! A bounded measurable test has the same norm as the linear
functional it induces on normal measures. Such tests therefore
form a closed subspace of the full dual. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial

open Network MeasureTheory Filter
open scoped Topology

variable {Ω ι : Type} [MeasurableSpace Ω]

namespace Tested

def embedding (Ω : Type) [MeasurableSpace Ω] : Table.Map Ω →ₗᵢ[ℝ] (N Ω →L[ℝ] ℝ) where
  toLinearMap := (N.eval Ω).flip.toLinearMap
  norm_map' L := by
    change ‖(N.eval Ω).flip L‖ = ‖L‖
    apply le_antisymm
    · exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L)
        fun M => (N.norm_pair M L).trans_eq (mul_comm _ _)
    refine (Table.norm_le (norm_nonneg _)).mpr (fun x => ?_)
    exact (((N.eval Ω).flip L).le_of_opNorm_le_of_le le_rfl
      (N.norm_dirac_le x)).trans_eq (mul_one _)

theorem closed : IsClosed {f : N Ω →L[ℝ] ℝ | Tested f} := by
  have he : {f : N Ω →L[ℝ] ℝ | Tested f} = Set.range (embedding Ω) := by
    ext f
    constructor
    · rintro ⟨L,hL⟩
      exact ⟨L,ContinuousLinearMap.ext fun M => (hL M).symm⟩
    rintro ⟨L,rfl⟩
    exact ⟨L,fun _ => rfl⟩
  rw [he]
  exact (embedding Ω).isometry.isClosedEmbedding.isClosed_range

theorem zero : Tested (fun _ : N Ω => (0:ℝ)) :=
  ⟨0,fun M => (map_zero (N.eval _ M)).symm⟩

variable {f g : N Ω → ℝ}

theorem add (hf : Tested f) (hg : Tested g) : Tested (fun M => f M + g M) := by
  obtain ⟨L,hL⟩ := hf
  obtain ⟨K,hK⟩ := hg
  exact ⟨L+K,fun M => by simp only [map_add,hL,hK]⟩

theorem sub (hf : Tested f) (hg : Tested g) : Tested (fun M => f M - g M) := by
  obtain ⟨L,hL⟩ := hf
  obtain ⟨K,hK⟩ := hg
  exact ⟨L-K,fun M => by simp only [map_sub,hL,hK]⟩

theorem mul (hf : Tested f) (r : ℝ) : Tested (fun M => r * f M) := by
  obtain ⟨L,hL⟩ := hf
  exact ⟨r • L,fun M => by simp only [map_smul,smul_eq_mul,hL]⟩

theorem sum {P : ι → N Ω → ℝ} (s : Finset ι) (h : ∀ i, Tested (P i)) :
    Tested (fun M => ∑ i ∈ s, P i M) := by
  choose L hL using h
  exact ⟨∑ i ∈ s, L i,fun M => by simp only [map_sum,hL]⟩

theorem series {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t : E} {a : ι → E} (ha : HasSum a t) (H : E →L[ℝ] (N Ω →L[ℝ] ℝ))
    (h : ∀ i, Tested (H (a i))) : Tested (H t) := by
  refine (closed (Ω := Ω)).mem_of_tendsto (H.hasSum ha) (.of_forall fun s => ?_)
  change Tested ⇑(∑ i ∈ s, H (a i))
  rw [show ⇑(∑ i ∈ s, H (a i)) = (fun M => ∑ i ∈ s, H (a i) M) from
    funext fun M => by rw [_root_.sum_apply]]
  exact sum s h

end Tested
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial
end
