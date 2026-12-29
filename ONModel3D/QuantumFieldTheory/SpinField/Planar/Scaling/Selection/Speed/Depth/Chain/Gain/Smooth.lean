module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Radial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Normalize.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Noise.Control

/-! One derivative budget controls every output coordinate on the
whole coarse vector space. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain

open Filter Recovery.Layer.Match Recovery.Letter
open UniqueCFT.Report (Law)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    {I A : Type} [Fintype I] [Fintype A]
    {T : (I → ℝ) → Law A} {L K t : ℝ}

theorem slope_continuous (h : Noise.Control f L) : Continuous (fderiv ℝ f) := by
  have hl : LipschitzWith ⟨L,h.nonneg⟩ (fderiv ℝ f) :=
    lipschitzWith_iff_norm_sub_le.mpr h.slope
  exact hl.continuous

theorem derivative_bound (h : Draw.Stable T K) (a : A) (x : I → ℝ) :
    ‖fderiv ℝ (fun y => (T y).mass a) x‖ ≤ K := by
  refine norm_fderiv_le_of_lip' ℝ h.nonneg (.of_forall fun y => ?_)
  rw [Real.norm_eq_abs,abs_sub_comm]
  exact (Finset.single_le_sum (f := fun b => |(T x).mass b - (T y).mass b|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ a)).trans (h.bound _ _)

theorem smooth (J : Type) [Fintype J] (ht : 0 < t) (ht' : t ≤ 1)
    (h : Draw.Stable T K) (hT : ∀ a x, AnalyticAt ℝ (fun u => (T u).mass a) x) :
    ∃ L ≥ (0:ℝ), ∀ a,
      let φ := fun x => (Normalize.table J t T x).mass a
      Noise.Control φ L ∧ ∀ x, ‖fderiv ℝ φ x‖ ≤ L := by
  have hc (a) : ContDiff ℝ 2 (fun x => (T x).mass a) :=
    AnalyticOnNhd.contDiff (fun x _ => hT a x)
  obtain ⟨B,hB,hb⟩ := Normalize.regular J ht hc
  have hs := Normalize.stable J h ht ht'
  refine ⟨max B _,hB.trans (le_max_left _ _),fun a => ⟨⟨hB.trans (le_max_left _ _),
    (hb a).1,fun x y => ((hb a).2 x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (norm_nonneg _))⟩,fun x => (derivative_bound hs a x).trans (le_max_right _ _)⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain
