module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Detector

/-! A single finite table at the last cutoff gives the whole response.
Its dyadic increments have common spatial and magnetic windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net

open Critical NonGaussian QFTInfra.Foundation MeasureTheory Filter
open Critical.Interaction hiding radius
open scoped Topology RealInnerProductSpace

open Scaling Scaling.Collision Fixed.Construction Fixed.Construction.Mesh
open Law.Sensor (measurement increment sum_increment)
open QFTInfra.WightmanAxiom (JointDistribution)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {N : MomentFamily 2}
    {J : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ D : ℝ}
    {W : Grid.Window} {H : Grid.Marks} {k : ℕ} {hk : 1 ≤ (k:ℝ)}
    {ψ : RealTest} {hm : HasProducts μ}

/-- The width of the largest cluster tends to zero. Both smoothed
and fixed sensor windows are allowed. -/
structure Schedule extends Support where
  a : ℝ → Spacing
  depth : ℝ → ℕ
  f : ℝ → RealTest
  g : ℝ → RealTest
  small : Tendsto (fun h => (a h).val * 2 ^ depth h) (𝓝[>] (0:ℝ)) (𝓝 0)
  windows : ∃ R : ℝ, ∀ᶠ h in 𝓝[>] (0:ℝ),
    tsupport ⇑(f h) ⊆ left ∧ tsupport ⇑(g h) ⊆ right ∧
      (∫ x, |f h x|) ≤ R ∧ (∫ x, |g h x|) ≤ R

namespace Schedule

variable (U : Schedule)

def radiusAt (h : ℝ) (n : ℕ) : ℝ := 203 * (U.a h).val * 2^n

theorem small_radius (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n ∈ Finset.range (U.depth h + 1),
      U.radiusAt h n ∈ Set.Ioo 0 δ := by
  have hl := U.small.const_mul 203
  rw [mul_zero] at hl
  filter_upwards [hl.eventually (gt_mem_nhds hδ)] with h hh n hn
  have ha : 0 < (U.a h).val := (U.a h).property
  refine ⟨by unfold radiusAt; positivity, lt_of_le_of_lt ?_ hh⟩
  rw [radiusAt, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ one_le_two (Nat.le_of_lt_succ (Finset.mem_range.mp hn))) ha.le)
    (by norm_num)

def observation (W : Grid.Window) (H : Grid.Marks) (k : ℕ) (hk : 1 ≤ (k:ℝ))
    (Δ : ℝ) (hm : HasProducts μ) (ψ : RealTest) (h : ℝ) : ℝ :=
  ∫ x in U.region, ∑ j, ⟪measurement W H k hk (2 ^ U.depth h) Δ (U.a h) x μ ψ j,
    probe hm (U.f h) (U.g h) 0⟫

theorem observation_eq (W : Grid.Window) (H : Grid.Marks) (k : ℕ) (hk : 1 ≤ (k:ℝ))
    (Δ : ℝ) (hm : HasProducts μ) (ψ : RealTest) (h : ℝ) :
    U.observation W H k hk Δ hm ψ h =
      ∫ x in U.region, ∑ n ∈ Finset.range (U.depth h + 1), ∑ j,
        ⟪increment W H k hk Δ (U.a h) x μ ψ n j,probe hm (U.f h) (U.g h) 0⟫ := by
  unfold observation
  congr 1
  funext x
  conv_rhs => rw [Finset.sum_comm]
  simp only [← sum_inner, sum_increment]

end Schedule

/-- An ordinary L² bound on the increments, summable across cutoff
scales, uniform in the mesh and its depth. -/
def SummableCost (W : Grid.Window) (H : Grid.Marks) (k : ℕ) (hk : 1 ≤ (k:ℝ))
    (Δ : ℝ) (μ : FieldLaw 2) (ψ : RealTest) : Prop :=
  ∃ p : ℕ → ℝ, Summable p ∧ (∀ n, 0 ≤ p n) ∧
    ∀ (a : Spacing) (x : Point 2) (n : ℕ) (j : Fin 3),
      (203*a.val*2^n)^(3-j.val) * ‖increment W H k hk Δ a x μ ψ n j‖ ≤ p n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net
end
