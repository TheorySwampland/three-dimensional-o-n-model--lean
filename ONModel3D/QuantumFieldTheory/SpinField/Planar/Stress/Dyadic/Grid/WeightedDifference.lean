module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Weighted

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Definition

/-! # One-step moments for an arbitrary bounded chain -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

open Mesh.Grid
open scoped ENNReal

variable {I : Type} [Fintype I] {T : Table I} {ν μ : Law} {r p : ℕ}
    {M a B L : ℝ} {w : Weight I}


variable {ℓ D : ℝ}

theorem strain_majorized (hT : Regular ν r a B T)
    (ha : 0 < a) (hB : 1 ≤ B) (hM : 1 ≤ M)
    (hL : 0 ≤ L) (hw : Bounded T M L w) :
    Difference.Majorized (L / 4096 * factor a B M I) (strain ν M w T) := by
  intro x y
  let _ : Nonempty I := ⟨T.root⟩
  have hs := size_six x (y - x)
  have he : (fun u => x u + (y - x) u) = y := by funext u; simp
  rw [he] at hs
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) (strain_bound hT ha hB hM hL hw _) 2).trans ?_
  rw [mul_pow, ← pow_mul]
  refine (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans_eq ?_
  unfold factor
  ring

theorem centered_step_lp (hT : Regular ν r a B T)
    (ha : 0 < a) (hB : 1 ≤ B) (hM : 1 ≤ M)
    (hL : 0 ≤ L) (hw : Bounded T M L w) (hp : 1 ≤ p) (hμ : Input ν r μ)
    (hℓ : 1 ≤ ℓ) (hD : dimension I ≤ D * M ^ 3)
    {S : SpinConfiguration 2 → SpinConfiguration 2} (hS : Measurable S)
    (hY : ∀ j, Posterior.Controlled μ a B (fun σ => T.signal j (S σ)))
    (hZ : ∀ j, Posterior.Controlled μ a B (fun σ => ℓ * (T.signal j (S σ) - T.signal j σ))) :
    let V := centered ν (root ν M w T)
    let G := fun σ => ℓ * (V (S σ) - V σ)
    MemLp G p μ.toMeasure ∧
      lpNorm G p μ.toMeasure ≤ 6 * D * (L / 4096) * momentPrice a B D p * M ^ 27 := by
  let V := centered ν (root ν M w T)
  let G := fun σ => ℓ * (V (S σ) - V σ)
  let F := L / 4096 * factor a B M I
  have hF : 0 ≤ F := mul_nonneg (by positivity) (factor_nonneg ha hB hM _)
  have hv : Measurable V := (measurable_root hT M w).sub measurable_const
  have hg : Measurable G := measurable_const.mul ((hv.comp hS).sub hv)
  have hd := dimension_pos I
  have hh : ∀ σ, ‖G σ‖ ≤ 4 * dimension I * F *
      (1 + Fintype.card (I × Fin 2) * noiseMoment + Difference.magnitude T.signal σ +
        Difference.magnitude (fun j τ => T.signal j (S τ)) σ +
        Difference.magnitude (fun j τ => ℓ * (T.signal j (S τ) - T.signal j τ)) σ) := by
    intro σ
    unfold G V centered
    rw [sub_sub_sub_cancel_right, Real.norm_eq_abs, abs_mul, abs_sub_comm, ← abs_mul]
    exact Difference.integral_difference hℓ hF (strain_majorized hT ha hB hM hL hw)
      (measurable_strain hT M w) (fun j => T.signal j σ) (fun j => T.signal j (S σ))
      (integrable_strain hT ha hB hM hL hw σ) (integrable_strain hT ha hB hM hL hw (S σ))
  obtain ⟨hi, hu⟩ := Difference.majorant_lp ha hB hp
    (by positivity : 0 ≤ 4 * dimension I * F) (hT.signal μ hμ) hY hZ hg hh
  refine ⟨hi, hu.trans ?_⟩
  have hD' : 0 < D := pos_of_mul_pos_left (hd.trans_le hD) (by positivity)
  have hc := cost_nonneg ha hB hM I (powerPrice_nonneg ha hB p)
  have he := mul_le_mul (mul_le_mul_of_nonneg_right hD
    (by positivity : 0 ≤ 6 * (L / 4096))) (cost_poly ha hB hM hD p)
    (by positivity) (by positivity)
  unfold F
  unfold cost at he
  exact le_trans (le_of_eq (by ring)) (le_trans he (le_of_eq (by ring)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root
end
