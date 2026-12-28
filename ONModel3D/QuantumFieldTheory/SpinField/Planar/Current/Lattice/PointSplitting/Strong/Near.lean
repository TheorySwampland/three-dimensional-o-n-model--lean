module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Strong.Wick
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Regular.Potter

/-!
# The pair in the presence of near spins

The strength of the pair is measured in its own magnetic unit. The lower
power of this unit and the pairing bound give a power of the physical
length and one integrable row for each spin.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Strong

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open Stress (position)
open Stress.Fixed (inverseWidth)
open Stress.Fixed.Construction.Response (mesh mesh_val)
open Insertion (word endRow endRow_bounds)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B C β γ : ℝ} {G : Mixed} {n : ℕ}

/-- The physical length of a pair, rounded up to an integer number of sites. -/
def length (a : Spacing) (ξ : Site) : ℝ := a.val * (reach ξ : ℝ)

/-- The rows of the spins at the two physical ends of the pair. -/
def rows (γ : ℝ) (e : Point 2) (x : Config 2 (n + 1)) : ℝ :=
  ∏ i, endRow γ (x 0 - e) (x 0 + e) (Fin.tail x) i

theorem rows_nonneg (γ : ℝ) (e : Point 2) (x : Config 2 (n + 1)) : 0 ≤ rows γ e x :=
  Finset.prod_nonneg fun i _ => zero_le_one.trans (endRow_bounds γ _ _ (Fin.tail x) i).1

private theorem algebra {a z Z f m Y A C T P s : ℝ} (ha : 0 < a) (hz : 0 < z) (hZ₀ : 0 ≤ Z)
    (hm : 0 < m) (hA : 0 ≤ A) (hT : 0 ≤ T) (hP : 0 ≤ P)
    (h₁ : m ^ 2 * |f| ≤ A * Z ^ 2) (hZ : Z ≤ C * Y * z) (h₂ : z ^ (n + 2) * |s| ≤ T * P) :
    |a⁻¹ ^ 2 * f * z ^ n * s| ≤ A * C ^ 2 * T * (Y ^ 2 / (a * m) ^ 2) * P := by
  have hs : (a * m) ^ 2 * z ^ 2 * |a⁻¹ ^ 2 * f * z ^ n * s| =
      (m ^ 2 * |f|) * (z ^ (n + 2) * |s|) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (pow_pos (inv_pos.mpr ha) 2),
      abs_of_pos (pow_pos hz n), pow_add]
    field_simp
  have hq : Z ^ 2 ≤ C ^ 2 * Y ^ 2 * z ^ 2 := by
    refine (pow_le_pow_left₀ hZ₀ hZ 2).trans_eq ?_
    ring
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < (a * m) ^ 2 * z ^ 2)
  rw [hs]
  calc
    _ ≤ (A * Z ^ 2) * (T * P) := mul_le_mul h₁ h₂ (by positivity) (by positivity)
    _ ≤ (A * (C ^ 2 * Y ^ 2 * z ^ 2)) * (T * P) := by gcongr
    _ = _ := by field_simp

/-- The bound at all separated ends, with one constant for all directions. -/
theorem pair_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hB : SpinPairMeasurement ν K Δ C B G)
    (hβ : 0 ≤ β) (hβ' : β < Δ) (hγ : Δ < γ) (n : ℕ) :
    ∃ E : ℝ, 0 < E ∧ ∃ N : ℕ, ∀ᶠ a : Spacing in atBot, ∀ (k : ℕ) (ξ : ℕ → Site),
      N ≤ reach (ξ k) → length a (ξ k) ≤ 1 → ∀ (l : Fin n → Fin 2) (x : Config 2 (n + 1)),
        Function.Injective (ends (x 0 - half a (ξ k)) (x 0 + half a (ξ k)) (Fin.tail x)) →
        |latticeCorrelation ν (observable ν z k) a (slots ξ l) (place a k ξ l x)| ≤
          E * length a (ξ k) ^ (2 * β - 2) * rows γ (half a (ξ k)) x := by
  obtain ⟨A, hA, hf⟩ := factor_bound hν hS h hB
  obtain ⟨D, hD, hd⟩ := word_bound hν hS h hγ
  obtain ⟨H, hH, hh⟩ := Stress.Fixed.Construction.SmallWindow.width_unit_bound hν hS h hβ hβ'
  obtain ⟨N, hN⟩ := eventually_atTop.mp hf
  let T := 2 * (((n : ℝ) + 3) * D) ^ (n + 2)
  have hT : 0 < T := by
    have : 0 < D := zero_lt_one.trans_le hD
    positivity
  refine ⟨A * H ^ 2 * T, by positivity, max N 1, ?_⟩
  filter_upwards [hd, hh] with a hd hh k ξ hξ hu l x hx
  let m := reach (ξ k)
  have hm : 0 < m := (le_max_right N 1).trans hξ
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hl : 0 < length a (ξ k) := mul_pos a.property hm'
  have hp : ∀ j, ‖position a (tips (ξ k) (place a k ξ l x) j) -
      ends (x 0 - half a (ξ k)) (x 0 + half a (ξ k)) (Fin.tail x) j‖ ≤ a.val / 2 :=
    Fin.cases (start_near a k ξ (x 0)) fun j => Fin.cases (stop_near a k ξ (x 0))
      (fun i => spin_near a k (l i) (x i.succ)) j
  have hw := hh ⟨m, hm⟩ hu
  have he : inverseWidth ⟨m, hm⟩ = mesh m := Subtype.ext (mesh_val hm).symm
  rw [he] at hw
  have h₁ := hd n 0 1 zero_ne_one l _ _ _ _ hx hp
  have h₂ := hd n 1 0 one_ne_zero l _ _ _ _ hx hp
  have h₃ : (z a).val ^ (n + 2) * |spinMoment ν (word 0 1 l) (tips (ξ k) (place a k ξ l x)) -
      spinMoment ν (word 1 0 l) (tips (ξ k) (place a k ξ l x))| ≤
        T * rows γ (half a (ξ k)) x := by
    refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (pow_nonneg (z a).property.le _)).trans ?_
    rw [mul_add]
    refine (add_le_add h₁ h₂).trans_eq ?_
    simp only [T, rows]
    ring
  rw [correlation_pair]
  refine (algebra a.property (z a).property (z (mesh m)).property.le hm' hA.le hT.le
    (rows_nonneg _ _ _) (hN m ((le_max_left N 1).trans hξ)
      (ξ k) rfl) hw h₃).trans_eq ?_
  have hr : length a (ξ k) ^ (2 * β - 2) = (length a (ξ k) ^ β) ^ 2 / (a.val * m) ^ 2 := by
    rw [Real.rpow_sub hl, mul_comm 2 β, Real.rpow_mul hl.le, Real.rpow_two, Real.rpow_two]
    rfl
  exact congrArg (fun t => A * H ^ 2 * T * t * rows γ (half a (ξ k)) x) hr.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Strong
end
