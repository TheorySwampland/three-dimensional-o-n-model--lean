module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Functional.Limit

/-!
# A spin word around a moving point

The cells of a translated word, seen from the cell of the translation,
differ from the cells of the word only by rounding. The centered word
fades with one constant for all translations.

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

/-- The sites of the translated word relative to the cell of the translation. -/
def offset (n : ℕ) (y : Config 2 m) (x : Point 2) (i : Fin m) : Site :=
  cell (mesh n) (y i + x) - cell (mesh n) x

theorem cell_far {n : ℕ} (hn : 0 < n) (p q : Point 2) :
    dist (cell (mesh n) p) (cell (mesh n) q) ≤ n * dist p q + 2 := by
  have h₁ := cell_close hn p
  have h₂ := cell_close hn q
  have he : real (cell (mesh n) p) - real (cell (mesh n) q) =
      (n : ℝ) • (p - q) + (real (cell (mesh n) p) - (n : ℝ) • p) -
        (real (cell (mesh n) q) - (n : ℝ) • q) := by
    rw [smul_sub]
    abel
  have h₃ := norm_sub_le ((n : ℝ) • (p - q) + (real (cell (mesh n) p) - (n : ℝ) • p))
    (real (cell (mesh n) q) - (n : ℝ) • q)
  have h₄ := norm_add_le ((n : ℝ) • (p - q)) (real (cell (mesh n) p) - (n : ℝ) • p)
  rw [← he] at h₃
  rw [norm_smul, Real.norm_natCast, ← dist_eq_norm] at h₄
  rw [dist_eq_norm (cell (mesh n) p), ← real_norm, real_sub]
  linarith only [h₁, h₂, h₃, h₄]

theorem exists_apart {y : Config 2 m} (hy : Function.Injective y) :
    ∃ d : ℝ, 0 < d ∧ ∀ i k, i ≠ k → d ≤ dist (y i) (y k) := by
  have he : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ i k, i ≠ k → d ≤ dist (y i) (y k) :=
    eventually_nhdsWithin_of_eventually_nhds (eventually_all.mpr fun i => eventually_all.mpr
      fun k => by
        by_cases hik : i = k
        · exact .of_forall fun _ hn => (hn hik).elim
        · exact (eventually_le_nhds (dist_pos.mpr (hy.ne hik))).mono fun _ hd _ => hd)
  obtain ⟨d, hd, hd₀⟩ := (he.and self_mem_nhdsWithin).exists
  exact ⟨d, hd₀, hd⟩

/-- One separation and one extent for all translations. -/
theorem offset_spread {y : Config 2 m} (hy : Function.Injective y) :
    ∃ ρ δ : ℝ, 0 ≤ ρ ∧ 0 < δ ∧ δ ≤ 1 ∧ ∀ᶠ n : ℕ in atTop, ∀ x : Point 2,
      Spread ρ δ n (offset n y x) := by
  obtain ⟨d, hd, hyd⟩ := exists_apart hy
  refine ⟨‖y‖ + 2, min 1 (d / 2), by positivity, by positivity, min_le_left _ _, ?_⟩
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (4 / d)] with n hn hnd x
  have hn₀ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h₄ : 4 ≤ n * d := (div_le_iff₀ hd).mp hnd
  refine ⟨fun i => ?_, fun i k hik => ?_⟩
  · have h₁ := cell_far hn (y i + x) x
    rw [dist_eq_norm (y i + x), add_sub_cancel_right] at h₁
    rw [offset, ← dist_eq_norm]
    have h₂ := mul_le_mul_of_nonneg_left (norm_le_pi_norm y i) (Nat.cast_nonneg (α := ℝ) n)
    linarith only [h₁, h₂, hn₀]
  · have h₁ := cell_dist hn (y i + x) (y k + x)
    rw [dist_add_right] at h₁
    rw [offset, offset, dist_sub_right]
    refine le_trans ?_ h₁
    have h₂ := mul_le_mul_of_nonneg_left (hyd i k hik) (Nat.cast_nonneg (α := ℝ) n)
    have h₃ := mul_le_mul_of_nonneg_right (min_le_right 1 (d / 2)) (Nat.cast_nonneg (α := ℝ) n)
    linarith only [h₂, h₃, h₄]

/-- The spins of a word around the origin of the translation. -/
def cluster (z : Spacing → Spacing) (l : Fin m → Fin 2) (y : Config 2 m) (x : Point 2)
    (n : ℕ) : Observable := spins z n l (offset n y x)

theorem cluster_fades (he : Extremal ν a b η r h A) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hl : IsConformalScalingLimit ν S z μ F W K Δ) (ht : BoundedTwist)
    (hG : Gains ν g C₀) (hg : 0 ≤ g) (hC : 0 < C₀) (hm : Even m) (l : Fin m → Fin 2)
    {y : Config 2 m} (hy : Function.Injective y) :
    ∃ D ρ : ℝ, 0 < D ∧ 0 ≤ ρ ∧ ∀ x : Point 2,
      Fades r g D ρ fun j => centered ν (cluster z l y x (r j)) := by
  obtain ⟨ρ, δ, hρ, hδ, hδ', hs⟩ := offset_spread hy
  obtain ⟨D, hD, hd⟩ := word_fades hν hS hl ht hG hg hC hm hρ hδ hδ'
  refine ⟨D, ρ + 3, hD, by linarith, fun x => ?_⟩
  filter_upwards [he.radii.eventually hs, he.radii.eventually hd] with j h₁ h₂
  exact ⟨(spins_bounded z (r j) l _).sub (.of_continuous continuous_const), h₂ l _ (h₁ x)⟩

/-- One bond fades with the power two. -/
theorem bond_fades (he : Extremal ν a b η r h A) (ht : BoundedTwist) (hp : BoundedPrediction)
    (z : Spacing → Spacing) : ∃ D : ℝ, 0 < D ∧ ∀ i : Fin 3,
      Fades r 2 D 16 fun j => slot z (r j) (.inr i) := by
  obtain ⟨D, hD, hd⟩ := bond_profile ht hp
  refine ⟨D, hD, fun i => ?_⟩
  filter_upwards [he.radii.eventually_ge_atTop 1] with j hj
  refine ⟨slot_bounded z (r j) _, fun n hn => ?_⟩
  have hj₁ : (1 : ℝ) ≤ r j := by exact_mod_cast hj
  have hn₁ : 16 ≤ n := by
    have h : (16 : ℝ) ≤ n := by linarith only [hn, hj₁]
    exact_mod_cast h
  have hrn : r j ≤ n := by
    have h : (r j : ℝ) ≤ n := by linarith only [hn, hj₁]
    exact_mod_cast h
  obtain ⟨w, hw⟩ := hd z (r j) hj i
  exact ⟨dependsOn_box_mono (by omega) (slot_support z (r j) _),
    (hw.bound n hn₁).trans (hw.above n hrn)⟩

/-- The translated cluster is the reading of the translated word. -/
theorem cluster_reading (z : Spacing → Spacing) (l : Fin m → Fin 2) (y : Config 2 m)
    (x : Point 2) (n : ℕ) : shift (cell (mesh n) x) (cluster z l y x n) =
      reading z n (Functional.shift x (Functional.word (.inl ∘ l) y)) := by
  funext σ
  rw [Functional.shift_word, Functional.reading_spin]
  change spins z n l (offset n y x) (fun u => σ (cell (mesh n) x + u)) = _
  rw [spins_apply, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine congrArg _ (Finset.prod_congr rfl fun i _ => ?_)
  rw [offset, add_sub_cancel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector
end
