module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Edge.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Expansion.Grid

/-!
# Sampling the double contact region

The two spectator labels are different, but their sites may agree.
Both the sampled center and each sampled spectator can move by one
mesh spacing. A finite covering estimate then sums over possible labels.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (norm_latticePoint_translationSite_sub_le)
open scoped Topology

namespace Slice

variable {n : ℕ}

/-- Two distinct spectator labels are close to the center. -/
def NearPair (r : ℝ) (Y : Config 2 (n+1)) : Prop :=
  ∃ i j : Fin n, i ≠ j ∧ ‖Y i.succ - Y 0‖ ≤ r ∧ ‖Y j.succ - Y 0‖ ≤ r

abbrev PairIndex (n : ℕ) := {ij : Fin n × Fin n // ij.1 ≠ ij.2}

def pairRegion (L : Set (Config 2 (n+1))) (r : ℝ) (ij : PairIndex n) :
    Set (Config 2 (n+1)) :=
  {Y ∈ L | ‖Fin.tail Y ij.val.1 - Y 0‖ ≤ r ∧ ‖Fin.tail Y ij.val.2 - Y 0‖ ≤ r}

theorem pairRegion_measurable {L : Set (Config 2 (n+1))} (hL : IsCompact L)
    (r : ℝ) (ij : PairIndex n) : MeasurableSet (pairRegion L r ij) := by
  have hm (i : Fin n) : MeasurableSet {Y : Config 2 (n+1) | ‖Fin.tail Y i - Y 0‖ ≤ r} :=
    measurableSet_le ((measurable_pi_apply i.succ).sub (measurable_pi_apply 0)).norm
      measurable_const
  exact hL.measurableSet.inter ((hm ij.val.1).inter (hm ij.val.2))

/-- Inflate a common compact set and the contact radii before passing from
sites to their half-open cells. -/
theorem sample_nearPair {L : Set (Config 2 (n+1))} (hL : IsCompact L) :
    ∃ L' : Set (Config 2 (n+1)), IsCompact L' ∧ ∀ (t : Spacing), t.val ≤ 1 →
      ∀ (R : ℕ+) (Y : Config 2 (n+1)) (d r : ℝ), t.val ≤ r →
        let Z := position (ratioMesh t R) ∘ indices (ratioMesh t R) Y
        Z ∈ L → NearPair (d*r) Z → ∃ ij, Y ∈ pairRegion L' ((d+2)*r) ij := by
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
  obtain ⟨i,j,hij,hi,hj⟩ := hn
  exact ⟨⟨(i,j),hij⟩, hb, hh i hi, hh j hj⟩

/-- A nonnegative local majorant on a finite measurable cover controls
both integrability and the integral of the absolute value. -/
theorem integral_cover {ι : Type*} [Fintype ι] {F : Config 2 n → ℝ}
    (hm : AEStronglyMeasurable F volume)
    (E : ι → Set (Config 2 n)) (hE : ∀ i, MeasurableSet (E i))
    (G : Config 2 n → ℝ) (hg : ∀ Y, 0 ≤ G Y) (hi : ∀ i, IntegrableOn G (E i))
    (hb : ∀ᵐ Y, F Y ≠ 0 → (∃ i, Y ∈ E i) ∧ |F Y| ≤ G Y) :
    Integrable F ∧ (∫ Y, |F Y|) ≤ ∑ i, ∫ Y in E i, G Y := by
  classical
  let H (i : ι) := (E i).indicator G
  have hh (i : ι) : Integrable (H i) := (integrable_indicator_iff (hE i)).mpr (hi i)
  have hpos (Y) (i : ι) : 0 ≤ H i Y := Set.indicator_nonneg (fun y _ => hg y) Y
  have hs : Integrable (fun Y => ∑ i, H i Y) := integrable_finsetSum _ (fun i _ => hh i)
  have he : ∀ᵐ Y, ‖F Y‖ ≤ ∑ i, H i Y := by
    filter_upwards [hb] with Y hY
    by_cases hy : F Y = 0
    · rw [hy, norm_zero]
      exact Finset.sum_nonneg (fun i _ => hpos Y i)
    obtain ⟨⟨i,hy'⟩, hle⟩ := hY hy
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => hpos Y j) (Finset.mem_univ i))
    simpa only [H, Set.indicator_of_mem hy', Real.norm_eq_abs] using hle
  have hf : Integrable F := hs.mono' hm he
  refine ⟨hf, ?_⟩
  simp only [← Real.norm_eq_abs]
  refine (integral_mono_ae hf.norm hs he).trans_eq ?_
  rw [integral_finsetSum _ (fun i _ => hh i)]
  exact Finset.sum_congr rfl fun i _ => integral_indicator (hE i)

/-- The grid sum can be tested against any finite measurable cover of
the contributing cells. No regularity of the site weights is needed. -/
theorem gridSum_cover {ι : Type*} [Fintype ι] (a : Spacing) (r : ℝ)
    (w : Config 2 n → ℝ) (X : (Fin n → Site) → ℝ)
    (E : ι → Set (Config 2 n)) (hE : ∀ i, MeasurableSet (E i))
    (G : Config 2 n → ℝ) (hg : ∀ Y, 0 ≤ G Y) (hi : ∀ i, IntegrableOn G (E i))
    (hb : ∀ᵐ Y : Config 2 n, w (position a ∘ indices a Y) ≠ 0 →
      (∃ i, Y ∈ E i) ∧ |w (position a ∘ indices a Y)| * |r * X (indices a Y)| ≤ G Y) :
    |r * gridSum a w X| ≤ ∑ i, ∫ Y in E i, G Y := by
  classical
  let F := fun Y => w (position a ∘ indices a Y) * (r * X (indices a Y))
  have hm : Measurable F :=
    (measurable_of_countable (fun x => w (position a ∘ x) * (r * X x))).comp
      (measurable_indices a)
  have he : ∀ᵐ Y, F Y ≠ 0 → (∃ i, Y ∈ E i) ∧ |F Y| ≤ G Y := by
    filter_upwards [hb] with Y hY hy
    rw [show F Y = w (position a ∘ indices a Y) * (r * X (indices a Y)) from rfl, abs_mul]
    exact hY (ne_zero_and_ne_zero_of_mul hy).1
  obtain ⟨hf,hle⟩ := integral_cover hm.aestronglyMeasurable E hE G hg hi he
  rw [← gridSum_const_mul, ← integral_step _ _ _ hf, ← Real.norm_eq_abs]
  simp only [← Real.norm_eq_abs] at hle
  exact (norm_integral_le_integral_norm F).trans hle

end Slice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid
end
