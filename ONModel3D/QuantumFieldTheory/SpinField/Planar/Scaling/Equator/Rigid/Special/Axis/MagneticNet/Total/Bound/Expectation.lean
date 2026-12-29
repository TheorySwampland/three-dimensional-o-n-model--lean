module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Bound.Translate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Sandwich.Real.Average
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Letter
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Chain.Real
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Sandwich.Boundary.Tube

/-! The uniform interior power estimate controls the vacuum expectation
of time averages, uniformly in the cutoff and each real translation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe

open Filter MeasureTheory QFTInfra.Foundation QFTInfra.WightmanAxiom
open Projection.Entire.Energy.Insertion
open scoped InnerProductSpace ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {C : ℂ → E →L[ℂ] E} {Ω : E} {k : ℕ} {A : ℝ} {B : ℕ → Fin k → E →L[ℂ] E}
    {χ : Fin k → ℝ → ℝ} (h : Clock C Ω) (hc : Controlled C B A)
    (hχ : ∀ i, ContDiff ℝ ∞ (χ i)) (hχc : ∀ i, HasCompactSupport (χ i))

include hc

private theorem Clock.averaged_expectation_bound :
    ∃ R : ℝ, ∀ n, ‖⟪Ω,(List.ofFn (fun i =>
      average h (hχ i).continuous (hχc i) (B n i))).prod Ω⟫_ℂ‖ ≤ R := by
  let b : Letter := ⟨0,0,(0,0)⟩
  obtain ⟨_,_,hm⟩ := Transfer.separated_plane_test
    (fun _ : Fin k => b.spatial_smooth) (fun _ => b.spatial_compact) (fun _ => b.spatial_mass)
  obtain ⟨hg,hgc,heq⟩ := Transfer.separated_smear_data hχ
    (fun _ => b.spatial_smooth) hχc (fun _ => b.spatial_compact)
  let g (X : Config 2 k) := ∏ i, Transfer.separatedTest (hχ i) b.spatial_smooth
    (hχc i) b.spatial_compact (X i)
  let P (n : ℕ) := amplitude C Ω (B n)
  let f (n j : ℕ) := Interior.reading (P n) (steps k) g j
  let v (n : ℕ) := ⟪Ω,(List.ofFn (fun i => average h (hχ i).continuous (hχc i) (B n i))).prod Ω⟫_ℂ
  let M (j : ℕ) := (A*16)^k * ∫ X, ‖jet (steps k) j g X‖
  have hder (n j : ℕ) (t : ℝ) (ht : 0 < t) : HasDerivAt (f n j) (f n (j+1) t) t :=
    Interior.reading_deriv (h.amplitude_diff (B n)) (Ordered.forward k) hg hgc j ht
  have hpow (n j : ℕ) (t : ℝ) (ht : 0 < t) (ht₁ : t ≤ 1) :
      ‖f n j t‖ ≤ M j * t^(-(2*(k:ℝ))) :=
    (Transfer.tube_reading_bound (g₀ := g) hg hgc (h.tube_bound hc n t ht ht₁) j).trans_eq (by dsimp [M]; ring)
  have h₀ (n : ℕ) : Tendsto (f n 0) (𝓝[>] 0) (𝓝 (v n)) := by
    have hn := h.real_integral (B n) hg.continuous hgc hm heq
    rw [Transfer.realValue_average h (B n) (fun i => (hχ i).continuous) hχc] at hn
    exact hn
  obtain ⟨L,_,hL⟩ := Transfer.boundary_modulus hder
    (fun j => ⟨M j, fun n t ht ht₁ => hpow n j t ht ht₁⟩) h₀
  refine ⟨L + M 0, fun n => ?_⟩
  have h1 : ‖f n 0 1‖ ≤ M 0 := by
    simpa only [Real.one_rpow, mul_one] using hpow n 0 1 one_pos le_rfl
  have hv := hL n 1 one_pos le_rfl
  rw [mul_one] at hv
  calc
    ‖v n‖ ≤ ‖v n - f n 0 1‖ + ‖f n 0 1‖ := norm_le_norm_sub_add _ _
    _ ≤ _ := add_le_add (by rwa [norm_sub_rev]) h1

theorem Clock.real_average_word_bound :
    ∃ R : ℝ, ∀ n (u : Fin k → ℝ), ‖⟪Ω,(List.ofFn (fun i =>
      realConjugate C (u i) (average h (hχ i).continuous (hχc i) (B n i)))).prod Ω⟫_ℂ‖ ≤ R := by
  by_contra! hf
  have hs (m : ℕ) := hf (m : ℝ)
  choose j u hu using hs
  obtain ⟨R,hR⟩ := h.averaged_expectation_bound (h.controlled_translate hc j u) hχ hχc
  obtain ⟨m,hm⟩ := exists_nat_gt R
  have hRm := hR m
  simp only [h.average_translate] at hRm
  exact (not_lt_of_ge hRm) (hm.trans (hu m))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe
