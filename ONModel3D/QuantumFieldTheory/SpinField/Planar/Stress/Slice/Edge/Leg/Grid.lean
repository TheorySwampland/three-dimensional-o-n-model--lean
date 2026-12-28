module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Edge.Leg.Mask

/-!
# The lattice word on the full single-contact region

The configuration cutoff can depend on the integer resolution, and
the lattice sites may coincide. The small excess of the magnetic power
is the only loss in the normalized estimate.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ p : ℝ}
variable {n : ℕ} {B d : ℝ} {f : Fin n → SpinTest 2} {A : Point 2 → Tensor}

open ConstructiveQFT.Model.Ising3D.ScalingLimit (norm_latticePoint_translationSite_sub_le)
open Slice

theorem Slice.sample_nearLeg {L : Set (Config 2 (n+1))} (hL : IsCompact L) :
    ∃ L' : Set (Config 2 (n+1)), IsCompact L' ∧ ∀ (t : Spacing), t.val ≤ 1 →
      ∀ (R : ℕ+) (Y : Config 2 (n+1)) (d r : ℝ), t.val ≤ r →
        let Z := position (ratioMesh t R) ∘ indices (ratioMesh t R) Y
        Z ∈ L → NearLeg (d*r) Z → ∃ i, Y ∈ Leg.region L' ((d+2)*r) i := by
  obtain ⟨M, hM⟩ := hL.isBounded.exists_norm_le
  refine ⟨Metric.closedBall 0 (M+1), isCompact_closedBall _ _, ?_⟩
  intro t ht R Y d r htr Z hZ hn
  have hr : ratioMesh t R ≤ t :=
    mul_le_of_le_one_right t.property.le (inv_le_one_of_one_le₀ (by exact_mod_cast R.pos))
  have he (i : Fin (n+1)) : ‖Z i - Y i‖ ≤ t.val :=
    (norm_latticePoint_translationSite_sub_le (ratioMesh t R).property (Y i)).trans hr
  have hb : Y ∈ Metric.closedBall (0 : Config 2 (n+1)) (M+1) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hZY : ‖Z - Y‖ ≤ t.val := (pi_norm_le_iff_of_nonneg t.property.le).mpr he
    exact (norm_le_norm_add_norm_sub _ _).trans (add_le_add (hM _ hZ) (hZY.trans ht))
  have hh (i : Fin n) (hi : ‖Z i.succ - Z 0‖ ≤ d*r) :
      ‖Y i.succ - Y 0‖ ≤ (d+2)*r := by
    have h := dist_triangle4 (Y i.succ) (Z i.succ) (Z 0) (Y 0)
    rw [dist_comm (Y i.succ) (Z i.succ)] at h
    simp only [dist_eq_norm] at h
    exact h.trans ((add_le_add (add_le_add ((he _).trans htr) hi) ((he _).trans htr)).trans_eq (by ring))
  obtain ⟨i,hi⟩ := hn
  exact ⟨i, hb, hh i hi⟩

/-- A site weight supported where at least one spectator is close to
the center. The same bound applies to every magnetic word. -/
theorem magneticPair_grid_leg (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hp : 2 * Δ < p) (hp' : p < 3)
    {L : Set (Config 2 (n+1))} (hL : IsCompact L) (hd : 0 ≤ d) {U : ℝ} (hU : 0 ≤ U) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in (atBot : Filter Spacing), ∀ (u : ℝ), t.val ≤ u → ∀ R : ℕ+,
      ∀ (l : Fin n → Fin 2) (j : Fin 3) (s : Bool) (i : Fin 2) (w : Config 2 (n+1) → ℝ),
        (∀ Y, w Y ≠ 0 → Y ∈ L ∧ |w Y| ≤ U ∧ NearLeg (d*u) Y) →
        |t.val ^ p * gridSum (ratioMesh t R) w (magneticPair ν z t R l j s i)| ≤
          C * u ^ 3 := by
  obtain ⟨L', hL', hs⟩ := sample_nearLeg hL
  obtain ⟨H, hH, hc⟩ := Leg.lattice_bound hν hS h hp n
  obtain ⟨C,hC,hb⟩ := Leg.masked_cost (by linarith [h.lower] : 0 < p) hp'
    hL' hd (mul_nonneg hU hH.le)
  refine ⟨C,hC,?_⟩
  filter_upwards [hc, eventually_le_atBot (⟨1, one_pos⟩ : Spacing)] with t ht h1 u hu R l j s i w hw
  let b := ratioMesh t R
  let F := fun Y => w (position b ∘ indices b Y) * magneticPair ν z t R l j s i (indices b Y)
  have hm : Measurable F :=
    (measurable_of_countable (fun x => w (position b ∘ x) * magneticPair ν z t R l j s i x)).comp
      (measurable_indices b)
  have hh : Integrable F ∧ |t.val ^ p * ∫ Y, F Y| ≤ C * u ^ 3 := by
    apply hb t h1 u hu j s F hm.aestronglyMeasurable
    filter_upwards [ht R l j s i] with Y hY hne
    obtain ⟨hZ,hw',hn⟩ := hw _ (ne_zero_and_ne_zero_of_mul hne).1
    refine ⟨hs t h1 R Y d u hu hZ hn, ?_⟩
    unfold F
    rw [abs_mul, mul_assoc]
    exact mul_le_mul hw' hY (abs_nonneg _) hU
  rw [← integral_step _ _ _ hh.1]
  exact hh.2

/-- Full lattice stress normalization with one nearby spectator. -/
theorem splitLattice_leg_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hp : 2 * Δ < p) (hp' : p < 3)
    (B : ℝ) (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A) (hd : 0 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in (atBot : Filter Spacing), ∀ (u : ℝ), t.val ≤ u →
      ∀ (R : ℕ+) (m : Config 2 (n+1) → ℝ), (∀ Y, |m Y| ≤ 1) →
        (∀ Y, m Y ≠ 0 → NearLeg (d*u) Y) →
        |splitLattice ν Δ B z t R f A m| ≤ C * (t.val ^ (2*Δ - 3 - p) * u ^ 3) := by
  obtain ⟨L, U, hL, hU, hw⟩ := testWeight_window hf hA
  obtain ⟨C, _, hc⟩ := magneticPair_grid_leg hν hS h hp hp' hL hd hU
  obtain ⟨D, hD, hsum⟩ := Leg.cubic_sum Δ B C hp' n
  refine ⟨D,hD,?_⟩
  filter_upwards [hc] with t ht u hu R m hm hn
  rw [splitLattice_eq_sum ν Δ B z t R hf hA m]
  apply hsum t u (t.property.trans_le hu).le
  intro l b j s i
  apply ht u hu R l j s i
  intro Y hY
  obtain ⟨h1, h2, h3⟩ := hw m l b Y (hm Y) hY
  exact ⟨h1, h2, hn Y h3⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid
end
