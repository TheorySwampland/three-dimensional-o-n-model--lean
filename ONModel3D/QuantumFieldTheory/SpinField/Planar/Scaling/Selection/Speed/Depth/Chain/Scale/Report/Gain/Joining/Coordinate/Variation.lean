module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Kelvin
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Positivity

/-! On the support of a regular magnetic window the relative
Kelvin weight tends uniformly to one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Reflection

open Filter Finset MeasureTheory Critical Stress QFTInfra.Foundation
open Critical.Interaction (Kernel)
open Stress.Geometry
open Stress.Multiple.Expansion.Window (Block Word Valid kelvin kelvin_acts)
open Stress.Shear.Net.Window (Atom)
open Spherical (Data Hall CompactBound)
open scoped Classical Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ d C ε : ℝ}
    {I : Type*} {l : Filter I} {k : I → Kernel 2} {δ : I → ℝ}

set_option maxHeartbeats 900000 in
theorem weight_limit (hd : Tendsto δ l (𝓝 Δ)) (w : Word) {y : Config 2 w.n}
    (hy : y ∈ tsupport (Stress.Shear.Net.Window.mass w.f)) :
    Tendsto (fun q : I × Config 2 w.n => kelvinFactor Δ (δ q.1) q.2) (l ×ˢ 𝓝 y) (𝓝 1) := by
  have hv : Tendsto (fun q : I × Config 2 w.n => 2*(δ q.1-Δ)) (l ×ˢ 𝓝 y) (𝓝 0) := by
    simpa only [Function.comp_def,sub_self,mul_zero] using
      ((hd.comp (tendsto_fst (g := 𝓝 y))).sub_const Δ).const_mul (2:ℝ)
  have ht (j : Fin w.n) : Tendsto (fun q : I × Config 2 w.n => QFTInfra.Foundation.radius (q.2 j))
      (l ×ˢ 𝓝 y) (𝓝 (QFTInfra.Foundation.radius (y j))) :=
    ((Stress.Geometry.continuous_radius.comp (continuous_apply j)).tendsto y).comp tendsto_snd
  have hp (j : Fin w.n) : 0 < QFTInfra.Foundation.radius (y j) :=
    Stress.Geometry.radius_pos (w.valid.inside j _ (w.valid.support hy j)).1
  have hh (j : Fin w.n) :
      Tendsto (fun q : I × Config 2 w.n => QFTInfra.Foundation.radius (q.2 j) ^ (2*(δ q.1-Δ)))
        (l ×ˢ 𝓝 y) (𝓝 1) := by
    simpa only [Real.rpow_zero] using (ht j).rpow hv (.inl (hp j).ne')
  unfold kelvinFactor
  simpa only [Finset.prod_const_one] using tendsto_finsetProd Finset.univ (fun j _ => hh j)

private theorem factor_small {Y : Type*} [TopologicalSpace Y] {S : Set Y}
    (hS : IsCompact S) {f : I × Y → ℝ}
    (hf : ∀ y ∈ S, Tendsto f (l ×ˢ 𝓝 y) (𝓝 1)) (he : 0 < ε) :
    ∀ᶠ i in l, ∀ y ∈ S, ‖f (i,y)-1‖ < ε := by
  let good (z : I × Y) := ‖f z-1‖ < ε
  have hh : ∀ᶠ p in l ×ˢ 𝓝ˢ S, good p := by
    refine hS.mem_prod_nhdsSet_of_forall ?_
    intro y hy
    change ∀ᶠ p in l ×ˢ 𝓝 y, good p
    exact (tendsto_iff_norm_sub_tendsto_zero.mp (hf y hy)).eventually (gt_mem_nhds he)
  exact hh.curry.mono fun _ hi _ hy => hi.self_of_nhdsSet _ hy

set_option maxHeartbeats 900000 in
theorem mass_limit (hd : Tendsto δ l (𝓝 Δ)) (w : Word) (he : 0 < ε) :
    ∀ᶠ i in l, ∀ y : Config 2 w.n,
      ‖Stress.Shear.Net.Window.mass (adjusted w Δ (δ i)).f y - Stress.Shear.Net.Window.mass w.f y‖ ≤ ε * ‖Stress.Shear.Net.Window.mass w.f y‖ := by
  have hh := factor_small (l := l) (f := fun q : I × Config 2 w.n => kelvinFactor Δ (δ q.1) q.2)
    (S := tsupport (Stress.Shear.Net.Window.mass w.f)) (Spherical.mass_compact w)
    (fun _ hy => weight_limit hd w hy) he
  filter_upwards [hh] with i hi y
  rw [adjusted_mass,← sub_one_mul,norm_mul]
  by_cases hy : Stress.Shear.Net.Window.mass w.f y = 0
  · simp only [hy,norm_zero,mul_zero,le_refl]
  exact mul_le_mul_of_nonneg_right (hi y (subset_tsupport _ hy)).le
    (norm_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Reflection
end
