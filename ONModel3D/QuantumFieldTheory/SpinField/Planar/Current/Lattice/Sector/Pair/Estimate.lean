module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Pair.Expand

/-!
# The functional on separated blocks around given points

One constant bounds the functional on all products of fading blocks. It
depends on the number of blocks only. Words around distant points have
no common position.

-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector

open Critical NonGaussian MeasureTheory Filter
open Stress.Fixed Stress.Fixed.Construction
open QFTInfra.LatticeMaximalCorrelation (shift)
open Critical.Interaction hiding radius
open Scaling
open Mesh.Grid (centered)
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction QFTInfra.Foundation
open Stress.Fixed.Construction.Response (mesh)
open Stress.Fixed.Gap.Screen.Flow (BoundedPrediction)
open Lattice.Bound (Base)
open Scaling.Collision (cell)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {F : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {m a b : ℕ}
  {η g C₀ : ℝ} {r h : ℕ → ℕ} {A : ℕ → ℝ}

/-- Fading blocks at the cells of points with mutual distances at least d. -/
theorem Extremal.blocks_value (he : Extremal ν a b η r h A) (hν : IsFreeBoundaryState betaChi ν)
    (ht : BoundedTwist) (m : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (X : Fin m → ℕ → Observable)
      (e D s : Fin m → ℝ), (∀ i, Fades r (e i) (D i) (s i) (X i)) → (∀ i, 0 ≤ e i) →
      (∀ i, 0 ≤ D i) → ∀ (p : Fin m → Point 2) (R d : ℝ), 2 ≤ d → (∀ i, 160 * s i ≤ d) →
        d ≤ 2 * R → (∀ i, ‖p i‖ ≤ R) → (∀ i k, i ≠ k → d ≤ dist (p i) (p k)) →
          Tame r (blocks X fun i j => cell (mesh (r j)) (p i)) ∧
            |value ν a b r h (blocks X fun i j => cell (mesh (r j)) (p i))| ≤
              C * R ^ 2 * ∏ i, D i * (160 / d) ^ e i := by
  obtain ⟨V, hV, hv⟩ := he.value_bound hν ht
  obtain ⟨P, hP, hc⟩ := WallGate.heatedPinning ht
  refine ⟨V * 144 * P ^ m, by positivity, ?_⟩
  intro X e D s hX he₀ hD p R d hd hs hdR hp hpp
  have hw := blocks_within (δ := d / 2) (R := R + 1) hP
    (fun n hn => (hc betaChi Threshold.betaChi_pos.le le_rfl n hn).1) he.radii hX he₀ hD
    (by linarith) (fun i => by linarith [hs i]) (by linarith)
    (x := fun i j => cell (mesh (r j)) (p i)) (fun i => ?_) fun i k hik => ?_
  · refine ⟨⟨_, _, _, hw⟩, (hv _ _ _ _ hw).trans ?_⟩
    have hq : (80 : ℝ) / (d / 2) = 160 / d := by
      field_simp
      norm_num
    rw [hq]
    have hprod : 0 ≤ ∏ i, D i * (160 / d) ^ e i :=
      Finset.prod_nonneg fun i _ => mul_nonneg (hD i) (Real.rpow_nonneg (by positivity) _)
    have hr : (4 * (R + 1 + d / 2)) ^ 2 ≤ 144 * R ^ 2 := by
      refine (pow_le_pow_left₀ (by linarith) (by linarith : 4 * (R + 1 + d / 2) ≤ 12 * R) 2).trans_eq ?_
      ring
    calc
      _ = V * (4 * (R + 1 + d / 2)) ^ 2 * (P ^ m * ∏ i, D i * (160 / d) ^ e i) := rfl
      _ ≤ V * (144 * R ^ 2) * (P ^ m * ∏ i, D i * (160 / d) ^ e i) := by gcongr
      _ = _ := by ring
  · filter_upwards [he.radii.eventually_ge_atTop 1] with j hj
    have hj₁ : (1 : ℝ) ≤ r j := by exact_mod_cast hj
    have h₁ := mul_le_mul_of_nonneg_left (hp i) (Nat.cast_nonneg (α := ℝ) (r j))
    linarith [cell_norm hj (p i)]
  · filter_upwards [he.radii.eventually_ge_atTop 2] with j hj
    have hj₂ : (2 : ℝ) ≤ r j := by exact_mod_cast hj
    have h₁ := cell_dist (by omega : 0 < r j) (p i) (p k)
    have h₂ := mul_le_mul_of_nonneg_left (hpp i k hik) (Nat.cast_nonneg (α := ℝ) (r j))
    nlinarith

/-- All letters of the word lie within s of the origin. -/
def Close (s : ℝ) (w : Functional.Word) : Prop := ∀ a ∈ w, ‖a.2‖ ≤ s

theorem close_word (l : Fin m → Base) (y : Config 2 m) : Close ‖y‖ (Functional.word l y) := by
  intro a ha
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp ha
  exact norm_le_pi_norm y i

theorem close_bond (i : Fin 3) : Close 0 (Functional.bondAt i 0) := by
  intro a ha
  rw [Functional.bondAt, Multiset.mem_singleton] at ha
  rw [ha, norm_zero]

theorem bond_shift (i : Fin 3) (p : Point 2) :
    Functional.shift p (Functional.bondAt i 0) = Functional.bondAt i p := by
  rw [Functional.shift_bondAt, zero_add]

/-- Words around distant points have no common position. -/
theorem close_apart {s t : ℝ} {w v : Functional.Word} {p q : Point 2} (hw : Close s w)
    (hv : Close t v) (h : s + t < dist p q) :
    ∀ a ∈ Functional.shift p w, ∀ b ∈ Functional.shift q v, a.2 ≠ b.2 := by
  intro a ha b hb he
  obtain ⟨a', ha', rfl⟩ := Multiset.mem_map.mp ha
  obtain ⟨b', hb', rfl⟩ := Multiset.mem_map.mp hb
  change a'.2 + p = b'.2 + q at he
  have h₁ : p - q = b'.2 - a'.2 := by
    rw [sub_eq_sub_iff_add_eq_add, add_comm p, he]
  have h₂ := norm_sub_le b'.2 a'.2
  rw [← h₁, ← dist_eq_norm] at h₂
  linarith [hw a' ha', hv b' hb']

theorem close_separated {s t : ℝ} {w v : Functional.Word} {p q : Point 2} (hw : Close s w)
    (hv : Close t v) (h : s + t < dist p q) (hw' : Functional.Separated w)
    (hv' : Functional.Separated v) :
    Functional.Separated (Functional.shift p w + Functional.shift q v) :=
  Functional.separated_add.mpr ⟨(Functional.separated_shift p).mpr hw',
    (Functional.separated_shift q).mpr hv', close_apart hw hv h⟩

/-- A centered cluster in terms of the reading of the translated word. -/
theorem cluster_shift (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (l : Fin m → Fin 2) (y : Config 2 m) (x : Point 2) (n : ℕ) (σ : SpinConfiguration 2) :
    shift (cell (mesh n) x) (centered ν (cluster z l y x n)) σ =
      reading z n (Functional.shift x (Functional.word (.inl ∘ l) y)) σ -
        ∫ τ, cluster z l y x n τ ∂ν.toMeasure := by
  rw [← cluster_reading]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector
end
