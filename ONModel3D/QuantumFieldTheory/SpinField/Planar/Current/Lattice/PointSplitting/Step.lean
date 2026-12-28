module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Detect

/-!
# One subtraction of the current

Suppose a pair minus some multiple of the current has the inverse square
bound up to a radius, with a small excess power below it. At all comparable
radii a further multiple of the current then leaves an arbitrarily small
fraction of this bound, as soon as the radius is large against the pair.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Response (mesh mesh_val mesh_vanishing)
open Stress.Fixed.Construction.ContactGrid (spinWord spinWord_bounded)
open Stress.Fixed.Construction.Displacement.Report (SingleBox)
open Stress.Fixed.Gap
open Stress.Fixed.Gap.Screen.Flow (BoundedPrediction)
open QFTInfra.Field.CorrelationFunction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {G : Mixed} {Δ δ ε a : ℝ}

/-- In the determinant sector every inversion-odd limit of degree at most
two, up to a positive gap, is a multiple of the current. -/
def Classified (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (G : Mixed) (δ : ℝ) : Prop :=
  ∀ n : ℕ → ℕ, Tendsto n atTop atTop → ∀ V : PointSource n, V.Degree (2 + δ) →
    (∀ j, Determinant (V.X j)) → ∀ H : PointSource.Family, V.Profile ν z H →
    (∀ (m : ℕ) (l : Fin m → Fin 2) (y : Config 2 m), Function.Injective (withCenter y) →
      H m l (withCenter (-y)) = -H m l (withCenter y)) → ∃ τ : Point 2, Multiple G H τ

/-- The inverse square bound up to the radius s, with an excess power. -/
def Envelope (ν : ProbabilityMeasure (SpinConfiguration 2)) (ξ : Site) (t : Point 2)
    (ε M : ℝ) (s : ℕ) : Prop :=
  ∀ k : ℕ, 16 * reach ξ ≤ k → k ≤ s →
    (k : ℝ) ^ 2 * prediction (residual ν ξ t) k ≤ M * ((s : ℝ) / k) ^ ε

/-- A sequence of residuals in units of their bounds. -/
def source (ν : ProbabilityMeasure (SpinConfiguration 2)) (ξ : ℕ → Site) (t : ℕ → Point 2)
    (M : ℕ → ℝ) (s : ℕ → ℕ) (hs : ∀ K : ℕ, ∀ᶠ j in atTop, K * (reach (ξ j) + 1) ≤ s j) :
    PointSource s where
  X j := ((s j : ℝ) ^ 2 / M j) • residual ν (ξ j) (t j)
  r j := reach (ξ j) + 1
  bounded j := (residual_bounded ν (ξ j) (t j)).smul _
  support j := fun _ _ h => congrArg (_ * ·) (residual_local ν (ξ j) (t j) h)
  shrinks := hs

variable {ξ : ℕ → Site} {t : ℕ → Point 2} {m : ℕ → ℝ} {s : ℕ → ℕ}
    {hs : ∀ K : ℕ, ∀ᶠ j in atTop, K * (reach (ξ j) + 1) ≤ s j}

/-- A floor of a positive fraction is comparable to the whole. -/
theorem floor_window (hs : ∀ K : ℕ, ∀ᶠ j in atTop, K * (reach (ξ j) + 1) ≤ s j) {u : ℝ}
    (hu : 0 < u) (hu' : u ≤ 1) : ∀ᶠ j in atTop, 16 * reach (ξ j) ≤ ⌊u * s j⌋₊ ∧
      ⌊u * s j⌋₊ ≤ s j ∧ 0 < ⌊u * s j⌋₊ ∧ (s j : ℝ) / ⌊u * s j⌋₊ ≤ 2 / u := by
  obtain ⟨N, hN⟩ := exists_nat_gt (16 / u)
  filter_upwards [hs N] with j hj
  have hN' : 16 < N * u := (div_lt_iff₀ hu).mp hN
  have hj' : (N : ℝ) * (reach (ξ j) + 1) ≤ s j := by exact_mod_cast hj
  have hr : (0 : ℝ) ≤ reach (ξ j) := Nat.cast_nonneg _
  have h₁ : 16 * ((reach (ξ j) : ℝ) + 1) ≤ u * s j := by
    calc
      _ ≤ (N * u) * ((reach (ξ j) : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right hN'.le (by positivity)
      _ = u * (N * ((reach (ξ j) : ℝ) + 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hj' hu.le
  have h₂ := Nat.lt_floor_add_one (u * (s j : ℝ))
  have h₃ : u * (s j : ℝ) / 2 ≤ ⌊u * s j⌋₊ := by linarith only [h₁, h₂, hr]
  have h₄ : 0 < (⌊u * s j⌋₊ : ℝ) := by linarith only [h₁, h₃, hr]
  refine ⟨Nat.le_floor ?_, ?_, Nat.cast_pos.mp h₄, ?_⟩
  · push_cast
    linarith only [h₁]
  · exact Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) hu')
  · rw [div_le_div_iff₀ h₄ hu]
    linarith only [h₃]

theorem source_prediction (hm : ∀ j, 0 < m j) (hε : 0 < ε)
    (hE : ∀ j, Envelope ν (ξ j) (t j) ε (m j) (s j)) {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) :
    ∀ᶠ j in atTop, prediction ((source ν ξ t m s hs).X j) ⌊u * s j⌋₊ ≤ (2 / u) ^ (2 + ε) := by
  filter_upwards [floor_window hs hu hu'] with j ⟨h₁, h₂, h₃, h₄⟩
  generalize ⌊u * (s j : ℝ)⌋₊ = k at h₁ h₂ h₃ h₄ ⊢
  have hk : 0 < (k : ℝ) := Nat.cast_pos.mpr h₃
  have hq : 0 < (s j : ℝ) := hk.trans_le (Nat.cast_le.mpr h₂)
  have hm' := hm j
  change prediction (((s j : ℝ) ^ 2 / m j) • residual ν (ξ j) (t j)) _ ≤ _
  rw [prediction_smul, abs_of_pos (by positivity)]
  have he := hE j _ h₁ h₂
  calc
    _ = ((s j : ℝ) / k) ^ 2 / m j * ((k : ℝ) ^ 2 *
        prediction (residual ν (ξ j) (t j)) k) := by field_simp
    _ ≤ ((s j : ℝ) / k) ^ 2 / m j * (m j * ((s j : ℝ) / k) ^ ε) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = ((s j : ℝ) / k) ^ (2 + ε) := by
      rw [Real.rpow_add (by positivity), Real.rpow_two]
      field_simp
    _ ≤ _ := Real.rpow_le_rpow (by positivity) h₄ (by positivity)

theorem source_degree (hm : ∀ j, 0 < m j) (hε : 0 < ε)
    (hE : ∀ j, Envelope ν (ξ j) (t j) ε (m j) (s j)) :
    (source ν ξ t m s hs).Degree (2 + ε) := by
  refine ⟨2 ^ (2 + ε), by positivity, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with u hu
  filter_upwards [source_prediction (hs := hs) hm hε hE hu.1 hu.2.le] with j hj
  refine hj.trans_eq ?_
  rw [Real.div_rpow zero_le_two hu.1.le, Real.rpow_neg hu.1.le, div_eq_mul_inv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting
end
