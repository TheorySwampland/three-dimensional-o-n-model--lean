module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Extension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Regular.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Antipodal

/-!
# Compact magnetic tests at the origin

A test places a finite magnetic word in a bounded region separated from
the insertion and all other magnetic centers. The index bounds both the
order and the compact set. It is independent of the mesh.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

namespace Gap

open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)

variable {m J J' : ℕ}

abbrev withCenter (y : Config 2 m) : Config 2 (m+1) := Fin.cons 0 y

/-- Finite-order configurations with the center distinguished at zero. -/
def band (m J : ℕ) : Set (Config 2 m) :=
  {y | ‖y‖ ≤ J ∧ ∀ i j : Fin (m + 1), i ≠ j →
    1 ≤ (J : ℝ) * dist (withCenter y i) (withCenter y j)}

theorem band_distinct {y : Config 2 m} (hy : y ∈ band m J) :
    Function.Injective (withCenter y) := by
  intro i j hij
  by_contra hne
  have h := hy.2 i j hne
  rw [hij, dist_self, mul_zero] at h
  exact zero_lt_one.not_ge h

theorem band_mono (hJ : J ≤ J') : band m J ⊆ band m J' := by
  intro y hy
  refine ⟨hy.1.trans (Nat.cast_le.mpr hJ), fun i j hij => ?_⟩
  exact (hy.2 i j hij).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hJ) dist_nonneg)

private theorem continuous_cons_zero (i : Fin (m + 1)) :
    Continuous (fun y : Config 2 m => withCenter y i) := by
  cases i using Fin.cases with
  | zero => exact continuous_const
  | succ j => simpa only [withCenter, Fin.cons_succ] using (continuous_apply j : Continuous
      (fun y : Config 2 m => y j))

theorem band_compact (m J : ℕ) : IsCompact (band m J) := by
  refine (isCompact_closedBall (0 : Config 2 m) (J : ℝ)).of_isClosed_subset ?_ ?_
  · unfold band
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_le continuous_norm continuous_const).inter ?_
    refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
    exact isClosed_le continuous_const
      (continuous_const.mul ((continuous_cons_zero i).dist (continuous_cons_zero j)))
  · intro y hy
    simpa only [Metric.mem_closedBall, dist_zero_right] using hy.1

theorem band_scale {y : Config 2 m} (hy : y ∈ band m J) {t : ℝ} (ht : 0 < t)
    {M : ℕ} (h₁ : t ≤ M) (h₂ : 1 ≤ (M : ℝ) * t) :
    t • y ∈ band m (M * J) := by
  have hc (i : Fin (m + 1)) : withCenter (t • y) i =
      t • withCenter y i := by
    cases i using Fin.cases <;> simp [withCenter]
  constructor
  · rw [norm_smul, Real.norm_of_nonneg ht.le, Nat.cast_mul]
    exact mul_le_mul h₁ hy.1 (norm_nonneg _) (Nat.cast_nonneg _)
  intro i j hij
  rw [hc, hc, dist_smul₀, Real.norm_of_nonneg ht.le, Nat.cast_mul, mul_mul_mul_comm]
  exact (hy.2 i j hij).trans (le_mul_of_one_le_left (by positivity) h₂)

/-- Moving centers converging to a distinct configuration eventually
belong to one fixed band. -/
theorem eventually_band {ι : Type*} {f : Filter ι} {y : Config 2 m}
    {x : ι → Config 2 m} (hx : Tendsto x f (𝓝 y)) (hy : Function.Injective (withCenter y)) :
    ∀ᶠ J : ℕ in atTop, ∀ᶠ j in f, x j ∈ band m J := by
  have hnorm := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop ‖y‖)
  have hd : ∀ᶠ J : ℕ in atTop, ∀ i l : Fin (m+1), ∀ _ : i ≠ l,
      ∀ᶠ j in f, 1 ≤ (J : ℝ) * dist (withCenter (x j) i) (withCenter (x j) l) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun l => eventually_all.mpr fun hil => ?_
    have hp := dist_pos.mpr (hy.ne hil)
    have ht := (((continuous_cons_zero i).tendsto y).comp hx).dist
      (((continuous_cons_zero l).tendsto y).comp hx)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop (dist (withCenter y i) (withCenter y l))⁻¹)] with J hJ
    exact (ht.const_mul (J : ℝ)).eventually_const_le ((inv_lt_iff_one_lt_mul₀ hp).mp hJ)
  filter_upwards [hnorm, hd] with J hu hJ
  refine (hx.norm.eventually_le_const hu).and ?_
  exact eventually_all.mpr fun i => eventually_all.mpr fun l =>
    eventually_all.mpr fun h => hJ i l h

/-- The local test families are all fixed-order magnetic words on
bounded, separated configurations at the indicated mesh. -/
def magneticTests (z : Spacing → Spacing) : Tests :=
  fun b n => { F | ∃ m : ℕ, m ≤ b ∧ ∃ (l : Fin m → Fin 2) (x : Fin m → Site),
    position (mesh n) ∘ x ∈ band m b ∧ F = spinWord z (mesh n) l x }

/-- The mixed continuum reading with the stress at the origin. -/
def target (G : ScalarStressKernel 2 (Fin 2)) (c : Part)
    (l : Fin m → Fin 2) (y : Config 2 m) : ℝ :=
  G (m+1) (Fin.cons (.inr (polarization c)) (.inl ∘ l)) (withCenter y)

/-- Compare one local insertion against all words in a given band. -/
def Approximates (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (G : ScalarStressKernel 2 (Fin 2)) (c : Part) (a : ℝ) (J n : ℕ) (X : Observable) (d : ℝ) :
    Prop :=
  ∀ m ≤ J, ∀ (l : Fin m → Fin 2) (x : Fin m → Site), position (mesh n) ∘ x ∈ band m J →
    |pairing ν X (spinWord z (mesh n) l x) - a * target G c l (position (mesh n) ∘ x)| ≤ d

/-- Convergence on each compact magnetic test class. -/
def Local.Presents {c : Part} {n : ℕ → ℕ} (Z : Local c n)
    (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (G : ScalarStressKernel 2 (Fin 2)) (a : ℝ) : Prop :=
  ∀ J : ℕ, ∀ d : ℝ, 0 < d → ∀ᶠ j in atTop, Approximates ν z G c a J (n j) (Z.X j) d

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {G : ScalarStressKernel 2 (Fin 2)} {c : Part} {a : ℝ}
    {n : ℕ → ℕ} {Z : Local c n}

theorem Local.Presents.along (h : Z.Presents ν z G a) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) :
    (Z.along hφ).Presents ν z G a := fun J d hd => hφ.eventually (h J d hd)

theorem Local.Presents.tendsto (h : Z.Presents ν z G a)
    (l : Fin m → Fin 2) (x : ℕ → Fin m → Site) {y : Config 2 m}
    (hy : Function.Injective (withCenter y))
    (hx : Tendsto (fun j => position (mesh (n j)) ∘ x j) atTop (𝓝 y))
    (hc : ContinuousAt (target G c l) y) :
    Tendsto (fun j => pairing ν (Z.X j) (spinWord z (mesh (n j)) l (x j))) atTop
      (𝓝 (a * target G c l y)) := by
  obtain ⟨J, hJ, he⟩ := ((eventually_ge_atTop m).and (eventually_band hx hy)).exists
  apply ((hc.tendsto.comp hx).const_mul a).congr_dist
  refine Metric.tendsto_nhds.mpr fun d hd => ?_
  filter_upwards [he, h J _ (half_pos hd)] with j hj hw
  rw [dist_zero_right, Real.norm_of_nonneg dist_nonneg, dist_comm, Real.dist_eq]
  exact lt_of_le_of_lt (hw m hJ l (x j) hj) (half_lt_self hd)

end Gap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
