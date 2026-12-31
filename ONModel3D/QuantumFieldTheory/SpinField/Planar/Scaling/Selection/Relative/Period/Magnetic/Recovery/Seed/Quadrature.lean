module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Oscillation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Quotient
public import Mathlib.Tactic.Linarith

/-! Summable errors for perturbed grid values, with equality of the limiting integral tested externally. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open MeasureTheory Filter Set
open QFTInfra.Foundation (Point)
open Local.Grid (selected tile point cover step)
open scoped Topology Classical symmDiff

variable {I E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (Point 2)} {a b C : ℝ}


open Local.Grid

variable [CompleteSpace E] {f : Point 2 → E} {ε δ : ℕ → ℝ}

theorem quadrature (h : Regular S) (hb : 1 < b) (hf : ∀ y ∈ S, ‖f y‖ ≤ C)
    (he : Summable ε) (he₀ : ∀ n, 0 ≤ ε n)
    (ho : ∀ᶠ n in atTop, ∀ y ∈ S, ∀ z ∈ S, ‖y-z‖ ≤ (b^n)⁻¹ → ‖f y - f z‖ ≤ ε n)
    (hd : Summable δ) (hd₀ : ∀ n, 0 ≤ δ n)
    (g : ℕ → Site → E) (hg : ∀ᶠ n in atTop, ∀ i ∈ selected ((b^n)⁻¹) S,
      ‖g n i - (((b^n)⁻¹)^3) • f (point ((b^n)⁻¹) i)‖ ≤ ((b^n)⁻¹)^3 * δ n) :
    Summable fun n => ‖(∑ i ∈ selected ((b^n)⁻¹) S, g n i) - ∫ x in S, f x‖ := by
  have h₀ := zero_lt_one.trans hb
  have hs := integrable h (modulus hb he ho) hf
  have hc := (count_summable h hb).tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one)
  refine ((hd.mul_left (volume.real S + 1)).add
    (((h.summable hb).mul_right C).add (he.mul_left (volume.real S)))).of_norm_bounded_eventually_nat ?_
  filter_upwards [hc,ho,hg] with n hn hm hk
  let a := (b^n)⁻¹
  have ha : 0 < a := by unfold a; positivity
  have hl : (selected a S).card*a^3 ≤ volume.real S + 1 := by
    change (selected a S).card*a^3-volume.real S < 1 at hn
    linarith
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (∑ i ∈ selected a S, (a^3) • f (point a i)) _).trans
    (add_le_add ?_ (estimate h ha hs hf (he₀ n) hm))
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hk).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hl (hd₀ n)

theorem weak_quadrature (P : I → E →L[ℝ] ℝ)
    (h : Regular S) (hb : 1 < b) (hf : ∀ y ∈ S, ‖f y‖ ≤ C)
    (he : Summable ε) (he₀ : ∀ n, 0 ≤ ε n)
    (ho : ∀ᶠ n in atTop, ∀ y ∈ S, ∀ z ∈ S, ‖y-z‖ ≤ (b^n)⁻¹ →
      ‖view P (f y - f z)‖ ≤ ε n)
    (hd : Summable δ) (hd₀ : ∀ n, 0 ≤ δ n)
    (g : ℕ → Site → E) (hg : ∀ᶠ n in atTop, ∀ i ∈ selected ((b^n)⁻¹) S,
      ‖view P (g n i - (((b^n)⁻¹)^3) • f (point ((b^n)⁻¹) i))‖ ≤ ((b^n)⁻¹)^3 * δ n)
    (t : E) (ht : ∀ i, P i t = ∫ x in S, P i (f x)) :
    Small (unseen P) (fun n => (∑ i ∈ selected ((b^n)⁻¹) S, g n i) - t) := by
  have hf' : ∀ y ∈ S, ‖(view P ∘ f) y‖ ≤ C :=
    fun y hy => (view_norm P _).trans (hf y hy)
  simp only [map_sub,map_smul] at ho hg
  have hi := integrable h (modulus hb he ho) hf'
  apply small P
  simp only [map_sub,map_sum,integrate P hi ht]
  exact quadrature h hb hf' he he₀ ho hd hd₀ (fun n i => view P (g n i)) hg


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
