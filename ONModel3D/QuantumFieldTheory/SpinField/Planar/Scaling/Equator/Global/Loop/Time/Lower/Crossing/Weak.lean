module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Crossing.Limit

/-! Vanishing ordered differences for arbitrary endpoint vectors in the ambient space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Crossing

open Filter Set Real
open Complex (I)
open scoped Topology

variable {ι : Type*} {V : Filter ι} {s u : ℝ}
    {g h : ι → ℂ → ℂ} {f : ℝ → ℂ}

theorem Passage.weak [V.NeBot] (m : Passage V s u g h)
    (hlim : ∀ a : ℝ, 0 < a → a < s → Tendsto
      (fun i => g i ((a:ℂ) + u*I) - h i ((a:ℂ) + -((u:ℂ)*I))) V (𝓝 (f a))) :
    Tendsto f (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨A,B,d,H,hA,hpos,hs,hu,hmatch⟩ := m
  have hzero : Tendsto (fun a : ℝ => (4*(11*B)/d)*a) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using hi.const_mul (4*(11*B)/d)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hzero
  filter_upwards [Ioo_mem_nhdsGT hpos] with a ha
  have he : Tendsto (fun i => exp (-(A i*(d*a)))) V (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (hA.atTop_mul_const (mul_pos hpos ha.1)))
  have ht := ((he.const_mul (10*B)).const_mul 2).const_add ((4*(11*B)/d)*a)
  rw [mul_zero,mul_zero,add_zero] at ht
  refine le_of_tendsto_of_tendsto (hlim a ha.1 (ha.2.trans_le hs)).norm ht ?_
  filter_upwards [hmatch] with i hi
  obtain ⟨_,m,n⟩ := hi
  exact m.bridge n hu ha.1.le ha.2

end Crossing

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
