module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Shell
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio.Limit

/-! At a nonterminal dyadic layer every magnetic site remains outside a
common small cube. Its radius is a fixed fraction of the shell radius.
This comparison uses the prediction of the stress before any magnetic
site is expanded. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology InnerProductSpace ContDiff

open Critical.Interaction (Kernel)
open QFTInfra.Field.CorrelationFunction
open NonGaussian

namespace ContactGrid

variable {n : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {J : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ} {a : ℕ → Spacing}
    {D : Calibration} {W : Part → Width} {b : Spacing}

variable {d R C L ζ ε F H : ℝ} {A : Tensor} {j k : ℕ}

/-- The near leg has not yet reached the final ball. -/
def Clear (b : Spacing) (j : ℕ) (bottom : Bool) (x : Site)
    (Y : Fin n → Finset Site) (g : Fin n → Site → ℝ) : Prop :=
  bottom = false → ∀ i y, y ∈ Y i → g i y ≠ 0 → shellSize j / 4 < b.val * ‖y - x‖

/-- Uniform signed bound at the current shell. -/
def LayerEstimate (ν : ProbabilityMeasure (SpinConfiguration 2)) (X : Observable)
    (z : Spacing → Spacing) (n : ℕ) (b : Spacing) (R d ζ C : ℝ) (j : ℕ) (bottom : Bool) : Prop :=
  ∀ (x : Site) (Y : Fin n → Finset Site) (g : Fin n → Site → ℝ) (l : Fin n → Fin 2)
    (u A : Fin n → ℝ), Envelope b R x Y g u A → (∀ i, shellSize j ≤ u i) →
    Clear b j bottom x Y g →
      |packetMoment ν X z b l x Y g| ≤ C * shellSize j ^ (-3 - ζ) * windowCost d u A

theorem Clear.beyond {x : Site} {Y : Fin n → Finset Site} {g : Fin n → Site → ℝ}
    (h : Clear b j false x Y g) {r : ℕ} (hr : b.val * r ≤ shellSize j / 32) :
    Beyond r x Y g := by
  intro i y hy hg hm
  have hn : ‖y - x‖ ≤ 8 * (r : ℝ) := by exact_mod_cast mem_box_norm.mp hm
  have h₁ := mul_le_mul_of_nonneg_left hn b.property.le
  linarith only [hr, h₁, h rfl i y hy hg]

/-- A comparison cube large enough for the stencil, and small enough
to avoid all the other sites. -/
theorem exists_outer_radius {P : ℕ} (hP : 0 < P) (hL : 32 * (P : ℝ) ≤ L)
    (hj : AtLayer (stopRadius L b D k W) j false) :
    ∃ r : ℕ, P * tensorRadius D k W ≤ r ∧ shellSize j / 64 ≤ b.val * r ∧
      b.val * r ≤ shellSize j / 32 := by
  let N := tensorRadius D k W
  have hn : 0 < N := tensorRadius_pos _ _ _
  have hu : L * (b.val * (N : ℝ)) ≤ shellSize j / 2 := by
    rw [← shellSize_succ]
    exact hj.2
  have hp : 0 < b.val := b.property
  have hb := shellSize_pos j
  have hl : (P : ℝ) * N ≤ shellSize j / (32 * b.val) := by
    rw [le_div_iff₀ (by positivity)]
    have hm := mul_le_mul_of_nonneg_right hL (by positivity : 0 ≤ b.val * (N : ℝ))
    linarith only [hu, hm, hb]
  let r := ⌊shellSize j / (32 * b.val)⌋₊
  have hr : P * N ≤ r := Nat.le_floor (by rw [Nat.cast_mul]; exact hl)
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast (Nat.mul_pos hP hn).trans_le hr
  have h₁ : shellSize j / (32 * b.val) < (r : ℝ) + 1 := Nat.lt_floor_add_one _
  have h₂ : (r : ℝ) ≤ shellSize j / (32 * b.val) := Nat.floor_le (by positivity)
  rw [div_lt_iff₀ (by positivity)] at h₁
  rw [le_div_iff₀ (by positivity)] at h₂
  refine ⟨r, hr, ?_, by linarith only [h₂]⟩
  linarith only [h₁, mul_le_mul_of_nonneg_left hr' hp.le]

/-- Exterior estimates hold uniformly in both schedules. The stopping
constant can be enlarged when additional constraints are imposed. -/
theorem outer_estimate (hD : Calibrated ν Δ B z D) (hε : 0 < ε)
    (hf : ∀ c, FiniteComparison ν Δ c ε F) (hs : ∀ c, TemplateStart ν Δ B z c ε H)
    (ha : Vanishing a) (hA : A.IsSymm) (hζ : 0 < ζ)
    (hc : ∃ C : ℝ, 0 < C ∧ ∃ r₀ : ℕ, ∀ᶠ b : Spacing in atBot,
      PacketComparison ν z n b R d C r₀) :
    ∀ᶠ L : ℝ in atTop, ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop, ∀ (j : ℕ) (W : Part → Width),
      AtLayer (stopRadius L (a k) D k W) j false →
        LayerEstimate ν (readTensor Δ B z D (a k) k A W) z n (a k) R d ζ C j false := by
  obtain ⟨C, hC, r₀, hc⟩ := hc
  obtain ⟨P, hP, E, hE, he⟩ :=
    hD.prediction_tensor_shell_uniform hε hf hs ha hA hζ one_pos
  let Q := max P r₀
  have hQ : 0 < Q := hP.trans_le (le_max_left _ _)
  filter_upwards [eventually_ge_atTop (32 * (Q : ℝ))] with L hL
  refine ⟨C * E * (1 / 64 : ℝ) ^ (-3 - ζ), by positivity, ?_⟩
  filter_upwards [he, (Ratio.tendsto_atBot_of_vanishing ha).eventually hc]
    with k hk hp j W hj x Y g l u A' hy _ hclear
  obtain ⟨r, hr, hlo, hhi⟩ := exists_outer_radius hQ hL hj
  have ht := tensorRadius_pos D k W
  have hr₀ : r₀ ≤ r := (le_max_right P r₀).trans ((Nat.le_mul_of_pos_right Q ht).trans hr)
  have hrP := (Nat.mul_le_mul_right _ (le_max_left P r₀)).trans hr
  have h₁ := hp r hr₀ _ (readTensor_bounded Δ B z D (a k) k A W)
    (dependsOn_box_mono ((Nat.le_mul_of_pos_left _ hP).trans hrP)
      (readTensor_dependsOn _ _ _ _ _ _ _ _)) x Y g l u A' hy (hclear.beyond hhi)
  have h₂ := hk W r hrP (hhi.trans (by linarith only [shellSize_le_one j]))
  have hj' := shellSize_pos j
  have h₃ := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < shellSize j / 64) hlo
    (by linarith : -3 - ζ ≤ 0)
  rw [div_eq_mul_one_div (shellSize j) 64, Real.mul_rpow hj'.le (by norm_num)] at h₃
  refine h₁.trans (mul_le_mul_of_nonneg_right ?_ (hy.cost_nonneg d))
  refine (mul_le_mul_of_nonneg_left (h₂.trans
    (mul_le_mul_of_nonneg_left h₃ hE.le)) hC.le).trans_eq ?_
  ring

end ContactGrid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
