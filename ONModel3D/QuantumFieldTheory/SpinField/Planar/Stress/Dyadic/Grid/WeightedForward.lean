module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.WeightedDifference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.WeightedShift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Mobile

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Definition

import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.WeightedMoment

/-! # One-step estimates under a public plan -/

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


variable {Ω : Type} [MeasurableSpace Ω] {D : Ω → Table I} {V : Ω → Weight I}

theorem raw_step_lp_of (π : ProbabilityMeasure Ω) (hP : MeasurablePlan M D)
    (hT : ∀ ω, Regular ν r a B (D ω))
    (hs : ∃ C : ℝ, ∀ ω u σ, |(D ω).signal u σ| ≤ C)
    (ha : 0 < a) (hB : 1 ≤ B) (hM : 1 ≤ M) (hL : 0 ≤ L)
    (hw : ∀ ω, Bounded (D ω) M L (V ω)) (hm : ∀ n i b, Measurable fun ω => V ω n i b)
    (hp : 1 ≤ p) (hμ : Input ν r μ)
    {D₀ K ℓ : ℝ} (hD : dimension I ≤ D₀ * M ^ 3) (hK : 0 ≤ K) (hℓ : 1 ≤ ℓ)
    {S : SpinConfiguration 2 → SpinConfiguration 2} (hS : Measurable S)
    (hY : ∀ ω j, Posterior.Controlled μ a B (fun σ => (D ω).signal j (S σ)))
    (hZ : ∀ ω j, Posterior.Controlled μ a B
      (fun σ => ℓ * ((D ω).signal j (S σ) - (D ω).signal j σ))) :
    let X := raw ν ℓ M K π D V
    let Y := fun σ => X (S σ) - X σ
    MemLp Y p μ.toMeasure ∧ lpNorm Y p μ.toMeasure ≤
      K * ℓ⁻¹ ^ 4 * (6 * D₀ * (L / 4096) * momentPrice a B D₀ p * M ^ 27) := by
  let F := fun ω => centered ν (root ν M (V ω) (D ω))
  let G := fun ω σ => ℓ * (F ω (S σ) - F ω σ)
  have hf := measurable_centered_with ν hP hm
  have hg : Measurable fun x : Ω × SpinConfiguration 2 => G x.1 x.2 :=
    measurable_const.mul ((hf.comp (measurable_fst.prodMk (hS.comp measurable_snd))).sub hf)
  have hD' : 0 < D₀ := pos_of_mul_pos_left ((dimension_pos I).trans_le hD) (by positivity)
  have hq := momentPrice_pos ha hB hD' p
  have hb (ω) := centered_step_lp (hT ω) ha hB hM hL (hw ω) hp hμ hℓ hD hS (hY ω) (hZ ω)
  obtain ⟨hi, hj⟩ := joint_moment (F := G) (π := π.toMeasure) hp
    (by positivity : 0 ≤ 6 * D₀ * (L / 4096) * momentPrice a B D₀ p * M ^ 27) hg hb
  obtain ⟨hU, hu⟩ := mean_le π (F := G) hp hg hi
  have ht := integrable_centered_plan π hP hT hs ha hB hM hL hw hm
  have he : (fun σ => raw ν ℓ M K π D V (S σ) - raw ν ℓ M K π D V σ) =
      (K * ℓ⁻¹ ^ 4) • (fun σ => ∫ ω, G ω σ ∂π.toMeasure) := by
    funext σ
    simp only [Pi.smul_apply, smul_eq_mul, G, F, raw]
    rw [integral_const_mul, integral_sub (ht _) (ht _)]
    field_simp
  dsimp only
  rw [he]
  refine ⟨hU.const_smul _, ?_⟩
  rw [lpNorm_const_smul, show ∀ x : ℝ, (↑‖x‖₊ : ℝ) = ‖x‖ from fun _ => rfl,
    Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ K * ℓ⁻¹ ^ 4)]
  exact mul_le_mul_of_nonneg_left (hu.trans hj) (by positivity)

open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

theorem raw_step_lp (hν : IsFreeBoundaryState betaChi ν)
    (W : Window) (H : Marks) {k : ℕ} {ℓ : ℝ}
    {V : Net.Public H → Weight (Net.Index k M)} {u : Site}
    (hk : 4 ≤ (k : ℝ)) (hℓ : 4 ≤ ℓ) (hM : 1 ≤ M) (hL : 0 ≤ L)
    (hw : ∀ ω, Bounded (Net.table W ν H k ℓ M ω) M L (V ω))
    (hm : ∀ n i b, Measurable fun ω => V ω n i b)
    (hp : 1 ≤ p) (hu : u ∈ box 1) (hμ : Input ν (Net.reach ℓ M + 1) μ) :
    let X := raw ν ℓ M ((k : ℝ)^3) (Net.law H) (Net.table W ν H k ℓ M) V
    let Y := fun σ => X (moveSpin u σ) - X σ
    MemLp Y p μ.toMeasure ∧ lpNorm Y p μ.toMeasure ≤
      (k : ℝ)^3 * ℓ⁻¹ ^ 4 * (6 * Net.capacity k * (L / 4096) * netPrice W k p * M ^ 27) := by
  have hμ' : Input ν (Net.reach ℓ M) μ := by
    rcases hμ with h | ⟨n, hn, he⟩
    · exact Or.inl h
    exact Or.inr ⟨n, by omega, he⟩
  have hP := Net.valid_plan W H hν hk hℓ hM
  exact raw_step_lp_of (Net.law H) (Net.measurable_table W ν H k ℓ M)
    (Net.regular_table W H hν hk hℓ M) hP.bounded (Signal.rate_pos _)
    ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _)) hM hL hw hm hp hμ'
    (Net.channels (by linarith : 1 ≤ (k : ℝ)) hM) (by positivity) (by linarith : 1 ≤ ℓ)
    (S := moveSpin u) (Posterior.shift u).measurable
    (fun ω => (Net.regular_translate W H hν hk hℓ hM hu ω).signal μ hμ)
    (Net.controlled_step W H hν hk hℓ hM hu hμ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root
end
