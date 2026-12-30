module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Conjugation.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Clock
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Ring

/-! The transfer matrix of the lattice plane is real. Complex conjugation of
functions commutes with lattice translations and with conditional
expectations. The real transfer step fixes its whole holomorphic group, which
conjugation therefore reverses in real time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Reality

open Equator.Loop.Time.Light Equator.Loop.Time.Light.Plane
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open Filter MeasureTheory StatisticalMechanics
open Equator.Plane (Bit)
open Equator.Plane.Bridge (Row Config hit)
open NonGaussian (betaChi)
open scoped ComplexConjugate InnerProductSpace

section Square

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

theorem square_inner (f g : Lp ℂ 2 μ) : ⟪star f, star g⟫_ℂ = ⟪g, f⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_star f, Lp.coeFn_star g] with a hf hg
  rw [hf, hg]
  simp only [Pi.star_apply, RCLike.inner_apply, RCLike.star_def, starRingEnd_self_apply]
  ring

/-- Complex conjugation of square integrable functions. -/
def square : Conjugation (Lp ℂ 2 μ) where
  act := {
    toFun := star
    invFun := star
    left_inv := star_star
    right_inv := star_star
    map_add' f g := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_star (f+g), Lp.coeFn_add f g, Lp.coeFn_add (star f) (star g),
        Lp.coeFn_star f, Lp.coeFn_star g] with a h₁ h₂ h₃ h₄ h₅
      rw [h₁, h₃, Pi.star_apply, h₂, Pi.add_apply, Pi.add_apply, h₄, h₅, star_add]
      rfl
    map_smul' z f := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_star (z • f), Lp.coeFn_smul z f, Lp.coeFn_smul (conj z) (star f),
        Lp.coeFn_star f] with a h₁ h₂ h₃ h₄
      rw [h₁, h₃, Pi.star_apply, h₂, Pi.smul_apply, Pi.smul_apply, h₄, star_smul]
      rfl
    norm_map' f := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      have h := congrArg Complex.re (square_inner μ f f)
      exact ((inner_self_eq_norm_sq (𝕜 := ℂ) (star f)).symm.trans h).trans
        (inner_self_eq_norm_sq (𝕜 := ℂ) f) }
  twice := star_star
  inner_eq := square_inner μ

theorem square_ae (f : Lp ℂ 2 μ) : ⇑((square μ).act f) =ᵐ[μ] fun a => conj (f a) := Lp.coeFn_star f

end Square

variable {ν : ProbabilityMeasure Config}

/-- Conjugation of the functions of the plane spins. -/
def whole (ν : ProbabilityMeasure Config) : Conjugation (Whole ν) :=
  restrict (square ν.toMeasure) _ fun f hf => by
    rw [mem_lpMeas_iff_aestronglyMeasurable] at hf ⊢
    exact (Complex.continuous_conj.comp_aestronglyMeasurable hf).congr (square_ae _ f).symm

theorem atom_real {s : Finset Bit} (x : Row s) : (whole ν).act (atom ν x) = atom ν x := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [square_ae ν.toMeasure (atom ν x).val, atom_ae ν x] with a h₁ h₂
  refine h₁.trans ?_
  rw [h₂]
  by_cases ha : a ∈ hit x <;> simp [ha]

theorem forward_real (hν : IsFreeBoundaryState betaChi ν) :
    Real (whole ν) (whole ν) (forward hν) := fun x => by
  apply Subtype.ext
  change (square ν.toMeasure).act ((lpMeas ℂ ℂ Recovery.Plane.face 2 ν.toMeasure).starProjection
    (timeTranslate hν 1 x.val)) = (lpMeas ℂ ℂ Recovery.Plane.face 2 ν.toMeasure).starProjection
      (timeTranslate hν 1 ((square ν.toMeasure).act x.val))
  rw [project _ _ fun f hf => ((whole ν).act ⟨f,hf⟩).property]
  congr 1
  apply Lp.ext
  have hp := (Thermal.Bond.shift_preserves hν (Pi.single 0 1)).quasiMeasurePreserving
  filter_upwards [square_ae ν.toMeasure (timeTranslate hν 1 x.val), timeTranslate_ae hν 1 x.val,
    timeTranslate_ae hν 1 ((square ν.toMeasure).act x.val),
    hp.ae_eq_comp (square_ae ν.toMeasure x.val)] with a h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃]
  exact h₄.symm

theorem transfer_real (hν : IsFreeBoundaryState betaChi ν) (p : Index) :
    Real (layer p) (layer p) (transfer (step hν) p) := by
  have hr : Real (whole ν) (layer p) (Plane.restrict ν p) :=
    align_real (fun z => atom_real z) (fun z => sample_real p z)
  exact hr.comp (((forward_real hν).comp (forward_real hν)).comp hr.adjoint)

/-- A real step fixes the real structure of its holomorphic group. -/
theorem diagonal_real {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [Fintype F] {J : Conjugation E} (D : Energy.Diagonal E F) {r : ℝ} (hr : 0 < r)
    (h : Real J J (D.run ((r : ℂ) * Complex.I))) (z : ℂ) (x : E) :
    J.act (D.run z x) = D.run (-conj z) (J.act x) := by
  classical
  let e (k : F) : E := D.basis.symm (EuclideanSpace.single k 1)
  have he (k : F) (w : ℂ) : D.run w (e k) = Complex.exp (Complex.I*w*(D.value k : ℂ)) • e k := by
    apply D.basis.injective
    ext j
    rw [D.coord, map_smul, PiLp.smul_apply, LinearIsometryEquiv.apply_symm_apply]
    by_cases hj : j = k
    · rw [hj, smul_eq_mul]
    · simp [hj]
  have hm (j k : F) (hn : D.basis (J.act (e k)) j ≠ 0) : D.value j = D.value k := by
    have hh := congrArg (fun y => D.basis y j) (h (e k))
    simp only [he, map_smulₛₗ, D.coord, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply] at hh
    have hc := mul_right_cancel₀ hn hh
    have hi (v : ℝ) : Complex.I * ((r:ℂ) * Complex.I) * (v:ℂ) = ((-(r*v) : ℝ) : ℂ) := by
      push_cast
      linear_combination (r:ℂ) * v * Complex.I_mul_I
    rw [hi, hi, ← Complex.ofReal_exp, ← Complex.ofReal_exp, Complex.conj_ofReal,
      Complex.ofReal_inj, Real.exp_eq_exp, neg_inj] at hc
    exact (mul_left_cancel₀ hr.ne' hc).symm
  have hk (k : F) (w : ℂ) : D.run w (J.act (e k)) =
      Complex.exp (Complex.I*w*(D.value k : ℂ)) • J.act (e k) := by
    apply D.basis.injective
    ext j
    rw [D.coord, map_smul, PiLp.smul_apply, smul_eq_mul]
    by_cases hj : D.basis (J.act (e k)) j = 0
    · rw [hj, mul_zero, mul_zero]
    · rw [hm j k hj]
  have hx : x = ∑ k, D.basis x k • e k := by
    apply D.basis.injective
    rw [map_sum]
    ext j
    simp [e, Finset.sum_apply, Pi.single_apply]
  rw [hx]
  simp only [map_sum, map_smul, map_smulₛₗ]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [he, hk, map_smulₛₗ, ← Complex.exp_conj]
  congr 3
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

theorem clock_reverses (hν : IsFreeBoundaryState betaChi ν) (t : ℕ → ℝ) :
    Reverses layer (clock hν t) := fun p z => by
  apply ContinuousLinearMap.ext
  intro x
  have hr := speed_pos t p
  have hd : Real (layer p) (layer p) ((clock hν t).T p ((((speed t p)⁻¹ : ℝ) : ℂ) * Complex.I)) := by
    intro y
    have hs : (clock hν t).T p ((((speed t p)⁻¹ : ℝ) : ℂ) * Complex.I) = _ :=
      Energy.motion_step (transfer (step hν)) (fun p => transfer_positive _ p (step_positive hν))
        (fun p => (transfer_norm _ p).trans (step_norm hν)) (speed_pos t) p
    rw [hs]
    simp only [smul_apply, add_apply, one_apply_eq_self, map_smulₛₗ, map_add, Complex.conj_ofReal]
    rw [transfer_real hν p y]
  have h := diagonal_real (J := layer p) (Energy.profile (transfer (step hν))
    (fun p => transfer_positive _ p (step_positive hν))
    (fun p => (transfer_norm _ p).trans (step_norm hν)) (speed_pos t) p) (inv_pos.mpr hr) hd z
      ((layer p).act x)
  rw [(layer p).twice] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Reality
end
