module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Scalar.Path
import Mathlib.Tactic.Positivity

/-! Freeze the norm of the smaller quarter test itself. The
physical operator norm does not enter this comparison. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Pass

open Critical Set Metric
open Level.Even.Sign (antipode)
open UniqueCFT.Geometry.Wedge (Motion)
open ContinuousLinearMap
open scoped InnerProductSpace Real

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {X : Set (ℝ → H)} {q s R : ℝ} {u v a : H}

omit [CompleteSpace H] in
theorem compare (h : Gap.Family X q) (hs : s ∈ Ioc (0:ℝ) 1)
    (hf : ∀ x ∈ X, ⟪u,x 1⟫_ℂ = ⟪v,x s⟫_ℂ)
    (ha : a ∈ Gap.initial X) : ‖⟪u,a⟫_ℂ‖ ≤ ‖v‖ * (‖a‖ * s^q) := by
  rcases eq_or_ne v 0 with rfl|hv
  · have hm : ∀ y ∈ (Submodule.span ℂ ((fun x : ℝ → H => x 1) '' X)), ⟪u,y⟫_ℂ = 0 := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨x,hx,rfl⟩ := hy
        exact (hf x hx).trans (inner_zero_left _)
      | zero => exact inner_zero_right _
      | add i j _ _ hi hj => rw [inner_add_right,hi,hj,add_zero]
      | smul c i _ hi => rw [inner_smul_right,hi,mul_zero]
    have he : ⟪u,a⟫_ℂ = 0 :=
      closure_minimal (s := (Submodule.span ℂ ((fun x : ℝ → H => x 1) '' X) : Set H))
        (t := {w | ⟪u,w⟫_ℂ = 0}) (fun _ hw => hm _ hw)
        (isClosed_eq (continuous_const.inner continuous_id) continuous_const) ha
    simp [he]
  have hp := norm_pos_iff.mpr hv
  let c := ((‖v‖⁻¹:ℝ):ℂ)
  have hc : ‖c‖ = ‖v‖⁻¹ := by
    rw [show c = ((‖v‖⁻¹:ℝ):ℂ) from rfl,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
  have hh := h.test (u := c • u) (v := c • v) hs
    (fun x hx => by rw [inner_smul_left,inner_smul_left,hf x hx])
    (by rw [norm_smul,hc,inv_mul_cancel₀ hp.ne']) ha
  rwa [inner_smul_left,norm_mul,Complex.norm_conj,hc,inv_mul_le_iff₀ hp] at hh

variable {Q : FieldLaw 2} {c Δ : ℝ} {k : Keeps Q antipode} {d : Scalar.Law Q c Δ}
    {M : Set ℂ → VonNeumannAlgebra H} {Ω : H} {U : Motion H} {S : Set H}
    {p : ℂ} {A : H →L[ℂ] H}

theorem reading (g : Scalar.Path M Ω U S d k p R q) (m : Seamless M)
    (hs : s ∈ Ioc (0:ℝ) 1) (hr : 0 < R) (ha : a ∈ Gap.initial g.samples)
    (hA : A ∈ M (ball p (s*R)))
    (hu : UniqueCFT.Modular.Cyclic (M (ball p (s*R))) Ω)
    (hv : UniqueCFT.Modular.Cyclic (M (ball p (s*R))).commutant Ω) :
    ‖⟪Quarter.test g.base.cyclic g.base.dual A (π/2),a⟫_ℂ‖ ≤
      ‖Quarter.test hu hv A (π/2)‖ * (‖a‖ * s^q) := by
  obtain ⟨r,he⟩ := g.shared s hs
  have hi : M (ball p (s*R)) ≤ M (ball p R) :=
    m.planar.isotone (ball_subset_ball (mul_le_of_le_one_left hr.le hs.2))
  have hn : ‖g.base.back r A‖ ≤ ‖Quarter.test hu hv A (π/2)‖ := by
    let L := r.embed.toContinuousLinearMap
    have hh : ‖adjoint L‖ ≤ 1 := by
      rw [LinearIsometryEquiv.norm_map]
      refine opNorm_le_bound _ zero_le_one fun z => ?_
      exact (r.embed.norm_map _).trans_le (by rw [one_mul])
    rw [Scalar.Chart.back,g.base.embed.norm_map]
    exact ((adjoint L).le_of_opNorm_le hh _).trans_eq (one_mul _)
  refine (compare g.family hs (v := g.base.back r A) ?_ ha).trans
    (mul_le_mul_of_nonneg_right hn (by have := hs.1; positivity))
  rintro _ ⟨b,rfl⟩
  simp only [g.first]
  exact g.base.match_test r hA hi _ _ b.property (g.atScale b s).property (he b)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Pass
