module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net.Small
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball.Law

/-!
# Reference tests moved to a center

A test of the reference cube is dilated and translated to a cube around
the center. Tests with converging places converge in sup norm.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net

open Critical NonGaussian Scaling Filter MeasureTheory Recovery QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open QFTInfra.Lattice.MaximalCorrelation renaming translate → slide
open Current.Lattice.Layer (mesh mesh_pos)
open Current.Lattice.Identify (sampled unit_power)
open Recovery.Smooth (center cube_eq_ball cube_bound)
open Scaling.Collision (cell)
open scoped Topology RealInnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ C d : ℝ} {s : Spacing} {a : ℕ → Spacing}

/-- The tests lie in the open cube of half-size s around the center. -/
def Around (c : Point 2) (s : ℝ) (f : SpinTest 2) : Prop :=
  HasCompactSupport ⇑f ∧ tsupport ⇑f ⊆ {y | ‖y - c‖ < s}

/-- A reference test moved to the center. -/
def carried (Δ : ℝ) (s : Spacing) (c : Point 2) (f : SpinTest 2) : SpinTest 2 :=
  s.val ^ (Δ - 3) • moved s (c - s.val • center) f

theorem carried_around (Δ : ℝ) (s : Spacing) (c : Point 2) {f : SpinTest 2} (hf : Inside f) :
    Around c s.val (carried Δ s c f) := by
  have hs : 0 < s.val := s.property
  let g : Point 2 → Point 2 := fun y => s.val • y + (c - s.val • center)
  have hg : Continuous g := by fun_prop
  have hsub : tsupport ⇑(carried Δ s c f) ⊆ g '' tsupport ⇑f := by
    refine closure_minimal (fun y hy => ?_) (hf.1.isCompact.image hg).isClosed
    refine ⟨s.val⁻¹ • (y - (c - s.val • center)), subset_tsupport _ fun h₀ => hy ?_, ?_⟩
    · change s.val ^ (Δ - 3) • f (s.val⁻¹ • (y - (c - s.val • center))) = 0
      rw [h₀, smul_zero]
    · change s.val • s.val⁻¹ • (y - (c - s.val • center)) + (c - s.val • center) = y
      rw [smul_inv_smul₀ hs.ne', sub_add_cancel]
  refine ⟨(hf.1.isCompact.image hg).of_isClosed_subset (isClosed_tsupport _) hsub, fun y hy => ?_⟩
  obtain ⟨u, hu, rfl⟩ := hsub hy
  have h₁ := hf.2 hu
  rw [cube_eq_ball, Metric.mem_ball, dist_eq_norm] at h₁
  change ‖s.val • u + (c - s.val • center) - c‖ < s.val
  have h₂ : s.val • u + (c - s.val • center) - c = s.val • (u - center) := by module
  rw [h₂, norm_smul, Real.norm_of_nonneg hs.le]
  exact mul_lt_of_lt_one_right hs h₁

/-- The moved tests converge in sup norm. -/
theorem moved_limit (f : SpinTest 2) (hf : HasCompactSupport ⇑f) (s : Spacing) {u₀ : Point 2}
    {u : ℕ → Point 2} {r : ℕ → ℝ} {r₀ e : ℝ} (hu : Tendsto u atTop (𝓝 u₀))
    (hr : Tendsto r atTop (𝓝 r₀)) (he : 0 < e) :
    ∀ᶠ k in atTop, ∀ y, ‖(r k • moved s (u k) f - r₀ • moved s u₀ f) y‖ ≤ e := by
  have hs : 0 < s.val := s.property
  obtain ⟨B, hB⟩ := hf.exists_bound_of_continuous f.continuous
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hc := hf.uniformContinuous_of_continuous f.continuous
  let e₁ := e / 2 / (|r₀| + 1)
  have he₁ : 0 < e₁ := by positivity
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.mp hc e₁ he₁
  have h₁ : ∀ᶠ k in atTop, |r k - r₀| < e / 2 / (B + 1) := by
    have h := Metric.tendsto_nhds.mp hr (e / 2 / (B + 1)) (by positivity)
    exact h.mono fun k hk => by rwa [Real.dist_eq] at hk
  have h₂ := Metric.tendsto_nhds.mp hu (s.val * δ) (by positivity)
  filter_upwards [h₁, h₂] with k h₁ h₂ y
  let p := s.val⁻¹ • (y - u k)
  let q := s.val⁻¹ • (y - u₀)
  have hpq : dist p q < δ := by
    rw [dist_eq_norm, show p - q = s.val⁻¹ • (u₀ - u k) by simp only [p, q]; module, norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr hs).le, inv_mul_lt_iff₀ hs, ← dist_eq_norm, dist_comm]
    exact h₂
  have h₃ := (hd hpq).le
  rw [dist_eq_norm] at h₃
  change ‖r k • f p - r₀ • f q‖ ≤ e
  have h₄ : r k • f p - r₀ • f q = (r k - r₀) • f p + r₀ • (f p - f q) := by module
  rw [h₄]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h₅ : |r k - r₀| * ‖f p‖ ≤ e / 2 := by
    refine (mul_le_mul h₁.le ((hB p).trans (by linarith : B ≤ B + 1)) (norm_nonneg _)
      (by positivity)).trans_eq ?_
    field_simp
  have h₆ : |r₀| * ‖f p - f q‖ ≤ e / 2 := by
    refine (mul_le_mul (by linarith : |r₀| ≤ |r₀| + 1) h₃ (norm_nonneg _)
      (by positivity)).trans_eq ?_
    simp only [e₁]
    field_simp
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net
end
