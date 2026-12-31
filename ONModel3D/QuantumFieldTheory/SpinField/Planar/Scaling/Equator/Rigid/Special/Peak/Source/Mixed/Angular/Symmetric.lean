module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Angular.Tube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Angle.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Evenizing the translated Gram coefficient recovers exactly the real
matrix element. Its restriction to a line is positive definite. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angular

open Filter Set Complex
open scoped Topology InnerProductSpace ComplexConjugate
open UniqueCFT.Diamond.Domain (TubeAxis)
open UniqueCFT.Geometry.Wedge (Translation Point)
open UniqueCFT.Entropy.Pressure (heat)
open Axis.Dilation (Continues along)
open Angle (LocalPositive strip)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T : Translation H} {u v : Point} {A B C : TubeAxis H} {x : H} {f : ℂ → ℂ}

theorem gram (T : Translation H) (u : Point) (x : H) (s t : ℝ) :
    ⟪T.op ((-s) • u) x,T.op ((-t) • u) x⟫_ℂ = ⟪x,T.op ((s-t) • u) x⟫_ℂ := by
  have h := (LinearIsometry.mk (T.op (s • u)).toLinearMap
    (fun z => (T.iso (s • u)).norm_map_of_map_zero (map_zero _) z)).inner_map_map
      (T.op ((-s) • u) x) (T.op ((-t) • u) x)
  change ⟪T.op (s • u) (T.op ((-s) • u) x), T.op (s • u) (T.op ((-t) • u) x)⟫_ℂ = _ at h
  have he : T.op (s • u) (T.op ((-s) • u) x) = x := by
    rw [neg_smul]
    exact DFunLike.congr_fun (T.mul_neg _) x
  rw [he] at h
  rw [← h,sub_eq_add_neg,add_smul,T.add]
  rfl

theorem real_axis (T : Translation H) (u : Point) (x : H) (s : ℝ) :
    (⟪x,T.op (s • u) x⟫_ℂ + ⟪x,T.op ((-s) • u) x⟫_ℂ) / 2 =
      ((⟪x,T.op (s • u) x⟫_ℂ).re : ℂ) := by
  have he := gram T u x s 0
  simp only [neg_zero,zero_smul,T.zero,one_apply_eq_self,sub_zero] at he
  rw [← inner_conj_symm x (T.op ((-s) • u) x),he,add_conj,ofReal_mul,ofReal_ofNat]
  ring

attribute [local instance] InnerProductSpace.complexToReal

theorem local_axis (hr : ∀ t : ℝ, f t = ((⟪x,T.op (t • u) x⟫_ℂ).re : ℂ)) :
    LocalPositive (fun t => f t) := by
  refine ⟨1,one_pos,?_⟩
  intro ι _ c r _
  let y (i : ι) := T.op ((-r i) • u) x
  have h := sq_nonneg ‖∑ i, c i • y i‖
  rw [← real_inner_self_eq_norm_sq] at h
  rw [sum_inner] at h
  simp only [inner_sum,real_inner_smul_left] at h
  simp only [real_inner_smul_right] at h
  simp only [real_inner_eq_re_inner ℂ,RCLike.re_to_complex,y,gram,← mul_assoc] at h
  simpa only [hr,ofReal_re] using h

theorem even_axis [CompleteSpace H] (ha : Continues A (along T u))
    (hb : Continues B (along T v)) (hc : Continues C (along T (u+v))) (y : ℝ → H)
    (hy : ∀ r ∈ Ioo (0:ℝ) 1, heat C (r/2) (y ((1-r)/2)) = y (1/2))
    {M : ℝ} (hm : 0 < M) (hd : ∀ s > 0, ‖y s‖ ≤ M / s^3) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f strip ∧
      (∃ D : ℝ, 0 < D ∧ ∀ z : ℂ, |z.im| < 1 → ‖f z‖ ≤ D / (1 - |z.im|)^6) ∧
      (∀ z, f (-z) = f z) ∧
      ∀ t : ℝ, f t = ((⟪y (1/2),T.op (t • (u-v)) (y (1/2))⟫_ℂ).re : ℂ) := by
  obtain ⟨g,hg,hb',he⟩ := strip_of_ray ha hb hc y hy hd
  refine ⟨fun z => (g z + g (-z))/2,?_,⟨4^6*M^2,by positivity,?_⟩,?_,?_⟩
  · intro z hz
    have hn : |(-z).im| < 1 := by simpa using (show |z.im| < 1 from hz)
    exact ((hg z hz).add ((hg _ hn).comp analyticAt_id.neg)).div_const
  · intro z hz
    have hh := hb' (-z) (by simpa using hz)
    simp only [neg_im,abs_neg] at hh
    rw [norm_div,norm_ofNat]
    linarith only [norm_add_le (g z) (g (-z)),hb' z hz,hh]
  · intro z
    simp only [neg_neg,add_comm]
  intro t
  change (g t + g (-(t:ℂ))) / 2 = _
  rw [← ofReal_neg,he,he,real_axis]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angular
end
