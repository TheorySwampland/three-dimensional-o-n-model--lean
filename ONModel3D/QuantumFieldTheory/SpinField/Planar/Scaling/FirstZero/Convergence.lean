module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Convergence.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Expansion
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Euler
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Word
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

/-! Mixed moments determine the generator locally uniformly. On a
neighborhood of a fixed amplitude the two-point bound supplies one
summable majorant for all orders and all sufficiently late laws. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero

open Collision Filter
open scoped Topology

variable {ι : Type} {L : Filter ι} {X : ι → FieldLaw 2} {μ : FieldLaw 2} {A : Source}

private theorem term_bound (hm : RegularLaw μ) (ha : Valid A) {B r : ℝ} {t : ℂ}
    (hb : ‖moment μ [A 0] [A 1]‖ ≤ B) (hr : ‖t‖ ≤ r) (k : ℕ) :
    ‖coefficient μ A k * (t ^ 2) ^ k‖ ≤ (B * r ^ 2) ^ k / k.factorial := by
  have hB := (norm_nonneg _).trans hb
  rw [norm_mul, norm_pow, norm_pow]
  refine (mul_le_mul ((coefficient_bound hm ha k).trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hb k) (Nat.cast_nonneg _)))
    (pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) hr 2) k)
    (by positivity) (by positivity)).trans_eq ?_
  rw [mul_pow, div_mul_eq_mul_div]

private theorem generator_joint (hx : ∀ i, RegularLaw (X i)) (hm : RegularLaw μ)
    (hl : HasFieldLimit L X μ) (ha : Valid A) (t : ℂ) :
    Tendsto (fun p : ι × ℂ => generator (X p.1) A p.2) (L ×ˢ 𝓝 t) (𝓝 (generator μ A t)) := by
  have hi : Tendsto (Prod.fst : ι × ℂ → ι) (L ×ˢ 𝓝 t) L := tendsto_fst
  have hz : Tendsto (Prod.snd : ι × ℂ → ℂ) (L ×ˢ 𝓝 t) (𝓝 t) := tendsto_snd
  have hb := ((tendsto_moment hl [A 0] [A 1]).norm.comp hi).eventually_le_const (lt_add_one _)
  have hr := hz.norm.eventually_le_const (lt_add_one _)
  have ht := tendsto_tsum_of_dominated_convergence (𝓕 := L ×ˢ 𝓝 t)
    (f := fun (p : ι × ℂ) k => coefficient (X p.1) A k * (p.2 ^ 2) ^ k)
    (g := fun k => coefficient μ A k * (t ^ 2) ^ k)
    (Real.summable_pow_div_factorial ((‖moment μ [A 0] [A 1]‖ + 1) * (‖t‖ + 1) ^ 2))
    (fun k => ((coefficient_tendsto hl A k).comp hi).mul ((hz.pow 2).pow k))
    ((hb.and hr).mono fun p hp k => term_bound (hx p.1) ha hp.1 hp.2 k)
  rw [(hasSum_generator hm ha t).tsum_eq] at ht
  exact ht.congr fun p => (hasSum_generator (hx p.1) ha p.2).tsum_eq

theorem generator_tendsto {ι : Type} {L : Filter ι} [L.NeBot] {X : ι → FieldLaw 2}
    {μ : FieldLaw 2} {A : Source} (hx : ∀ i, RegularLaw (X i))
    (hl : HasFieldLimit L X μ) (ha : Valid A) :
    TendstoLocallyUniformly (fun i => generator (X i) A) (generator μ A) L := by
  have hm := RegularLaw.of_limit hx hl
  exact tendstoLocallyUniformly_iff_forall_tendsto.mpr fun t =>
    ((((continuous_generator hm ha).tendsto t).comp tendsto_snd).prodMk_nhds
      (generator_joint hx hm hl ha t)).mono_right (nhds_le_uniformity _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero
