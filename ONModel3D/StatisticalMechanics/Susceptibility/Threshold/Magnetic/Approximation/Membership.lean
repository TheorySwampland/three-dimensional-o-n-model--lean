module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic.Approximation.Fixed
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Projection.Membership
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Expansion

/-! The two signed differences preserve finite magnetic expansions. Spin
reversal is implemented by negating all the window weights. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic

open MeasureTheory QuantumFieldTheory.SpinField.Planar.Stress.Fixed
open Construction Construction.Displacement
open Construction.Displacement.Report
open PhaseDiagram (rotateConfig)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X : Observable} {n r : ℕ}

local notation "N" => rotateConfig (N := 2) (LinearIsometryEquiv.neg ℝ)

private theorem reverse_word (hX : Fold.Word ν n r X) : Fold.Word ν n r (X ∘ N) := by
  obtain ⟨m, hm, i, w, hw, rfl⟩ := hX
  refine ⟨m, hm, i, fun j x => -w j x, fun j x hx => ?_, ?_⟩
  · rw [abs_neg]
    exact hw j x hx
  funext σ
  simp only [Function.comp_apply, Finset.prod_apply, Signal.field]
  refine Finset.prod_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => ?_
  change w j x * -(σ x).val (i j) = -w j x * (σ x).val (i j)
  rw [neg_mul, mul_neg]

private theorem reverse_mem (hX : X ∈ Fold.polynomial ν n r) : X ∘ N ∈ Fold.polynomial ν n r := by
  obtain ⟨m, hm, a, Z, ha, hZ, rfl⟩ := hX
  refine ⟨m, hm, a, fun i => Z i ∘ N, ha, fun i => reverse_word (hZ i), ?_⟩
  funext σ
  simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply]

private theorem half_sub_mem {Y : Observable} (hX : X ∈ Fold.polynomial ν n r)
    (hY : Y ∈ Fold.polynomial ν n r) : (1/2:ℝ) • (X-Y) ∈ Fold.polynomial ν (n+n) r := by
  have hm := Expansion.smul hY (by norm_num : |(-1:ℝ)| ≤ 1)
  rw [neg_one_smul] at hm
  rw [sub_eq_add_neg]
  exact Expansion.smul (Expansion.add hX hm) (by norm_num)

theorem project_mem (hX : X ∈ Fold.polynomial ν n r) :
    project X ∈ Fold.polynomial ν (n+n+(n+n)) r := by
  have hs := half_sub_mem hX (reverse_mem hX)
  exact half_sub_mem hs (Report.Projection.flip_mem hs)

private theorem spin_half (X : Observable) (σ τ : SpinConfiguration 2)
    (h : ∀ x, (τ x).val = -(σ x).val) :
    (X - X ∘ N) τ = -(X - X ∘ N) σ := by
  have ht : N σ = τ := funext fun x => Subtype.ext (h x).symm
  have hs : N τ = σ := by
    funext x
    apply Subtype.ext
    change -(τ x).val = (σ x).val
    rw [h, neg_neg]
  rw [Pi.sub_apply, Pi.sub_apply, Function.comp_apply, Function.comp_apply, hs, ht, neg_sub]

theorem project_test (hX : X ∈ Fold.polynomial ν n r) : Test (3*r) (project X) := by
  have hp := project_mem hX
  refine ⟨⟨Expansion.bounded hp, (Expansion.properties hp).2,
    fun _ h => (Set.notMem_empty _ h).elim, ?_⟩, ?_⟩
  · intro σ
    change Fold.flip (project X) σ = _
    rw [project, Fold.flip_smul, Fold.flip_skew, smul_neg]
    rfl
  · intro σ τ h
    unfold project Fold.skew Fold.flip
    simp only [Pi.smul_apply, Pi.sub_apply]
    have ht := spin_half X σ τ h
    have hm := spin_half X (σ ∘ Fold.M) (τ ∘ Fold.M) (fun x => h (Fold.M x))
    simp only [Pi.sub_apply] at ht hm
    rw [ht, hm, smul_neg, smul_neg, neg_sub_neg]
    simp only [smul_sub, neg_sub]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic
