module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Angle.Vertical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Reach
public import UniqueCFT.Field.Spectrum.Gram
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null.Vector
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.EMetricSpace.Lipschitz

/-! A total family of short analytic orbits determines a vector orbit on
the full strip. Uniform boundedness permits passage from the test vectors
to arbitrary matrix elements. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Complex Filter Set
open UniqueCFT.GNS.Spectrum.Wick (Total)
open Rigid.Special.Axis.MagneticNet.Null (differentiable_of_inner)
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {ι : Type*} {v : ι → E} {U : ℝ → E ≃ₗᵢ[ℂ] E} {g : ℝ → E} {d : ℝ}

theorem differentiable_of_total (hv : Total v) {F : ℂ → E} {D : Set ℂ} {M : ℝ} (ho : IsOpen D)
    (hb : ∀ z ∈ D, ‖F z‖ ≤ M)
    (h : ∀ i, DifferentiableOn ℂ (fun z => ⟪v i,F z⟫_ℂ) D) : DifferentiableOn ℂ F D := by
  refine differentiable_of_inner ho hb (fun x => hv.induction
    (P := fun y => DifferentiableOn ℂ (fun z => ⟪y,F z⟫_ℂ) D) ?_ h ?_ ?_ ?_ x)
  · refine isClosed_of_closure_subset fun x hx => ?_
    obtain ⟨q,hq,ht⟩ := mem_closure_iff_seq_limit.mp hx
    obtain ⟨R,hR⟩ := ht.norm.bddAbove_range
    refine (UniqueCFT.NormalFamily.analytic_limit (Q := fun n z => ⟪q n,F z⟫_ℂ)
      (M := R*M) (l := atTop) ho (fun n => ?_) (fun n z hz => ?_) (fun z _ => ?_)).differentiableOn
    · exact DifferentiableOn.analyticOnNhd (hq n) ho
    · have hr : ‖q n‖ ≤ R := hR ⟨n,rfl⟩
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul hr (hb z hz) (norm_nonneg _) ((norm_nonneg _).trans hr))
    · exact ht.inner tendsto_const_nhds
  · simp only [inner_zero_left]
    exact differentiableOn_const _
  · intro x y hx hy
    simp only [inner_add_left]
    exact hx.add hy
  · intro c x hx
    simp only [inner_smul_left]
    exact hx.const_mul _

omit [CompleteSpace E] in
private theorem short_continuous (hv : Total v) (h : ∀ i, ∃ a F, ShortOrbit U g d (v i) a F) :
    Continuous fun p : E × ℝ => U p.2 p.1 := by
  refine continuous_prod_of_dense_continuous_lipschitzWith _ 1 hv ?_ (fun t => (U t).isometry.lipschitzWith)
  intro x hx
  change x ∈ Submodule.span ℂ (range v) at hx
  change Continuous fun t => U t x
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,rfl⟩ := hy
    obtain ⟨a,F,hF⟩ := h i
    simp_rw [← hF.real]
    exact hF.cont.comp_continuous continuous_ofReal (fun t => by simp [hF.pos.le])
  | zero => simp only [map_zero]; exact continuous_const
  | add x y _ _ h₁ h₂ => simp only [map_add]; exact h₁.add h₂
  | smul c x _ h₁ => simp only [map_smul]; exact h₁.const_smul c

/-- Angular continuation from short orbits of a total family. -/
theorem reach_of_total (hv : Total v) (hu : ∀ t y, U (-t) (U t y) = y)
    (hg : Continuous g)
    (h : ∀ i, ∃ a F, ShortOrbit U g d (v i) a F) :
    Reach (fun t => U t) (g 0) (g d) d := by
  let F (z : ℂ) := U z.re (g z.im)
  have hc : Continuous F := (short_continuous hv h).comp ((hg.comp continuous_im).prodMk continuous_re)
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := 0) (b := d)).exists_bound_of_continuousOn hg.continuousOn
  have hb (z : ℂ) (hz : 0 ≤ z.im) (hz' : z.im ≤ d) : ‖F z‖ ≤ M :=
    ((U z.re).norm_map _).trans_le (hM _ ⟨hz,hz'⟩)
  refine ⟨F,?_,hc.continuousOn,⟨M,hb⟩,fun t => by simp [F],fun t => by simp [F]⟩
  have ho : IsOpen {z : ℂ | 0 < z.im ∧ z.im < d} :=
    (isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)
  refine differentiable_of_total hv ho (fun z hz => hb z hz.1.le hz.2.le) fun i => ?_
  obtain ⟨a,G,hG⟩ := h i
  exact hG.differentiable hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
