module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Margin.Size

/-! The active vertex as a start weight. The relative time estimates bound the loads of all marked chains to the panel, also for local starts in the panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order

open MeasureTheory Filter QFTInfra.Foundation
open Bridge Bridge.Chain Bridge.Chain.Marks
open Threshold
open Height.Wave (Space)
open State (Window Arrival place potential)
open Relative (duration duration_pos Pristine)
open NearLeg (width)
open Bridge.Prediction (mem_observedSites observedSites)
open scoped ENNReal Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : Arrival} {M v : ℕ}
  {f h φ : Space → ℝ} {R p C : ℝ} {l : List (Space → ℝ)} {x : ↥S.box}

/-- Several clocks are at most a power of the relative time in the panel. -/
theorem clocks_panel (hν : IsFreeBoundaryState betaChi ν) (hM : 16 ≤ M) (hR : R < 16) (hC : 0 ≤ C)
    (hl : Windows l R) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (S : Arrival) (v : ℕ) (h : S.Ready M v),
      width ν p v ≤ C * Qualification.amplitude ν (2^v) → ∀ r : ↥S.box → ℝ, r ≤ S.q →
        (medium hν v S h.intact.nonneg).clocks l r ≤
          K * Marked.unitTime (S.panel v) (duration ν p v) r ^ l.length := by
  induction l with
  | nil => exact ⟨1,zero_le_one,fun S v h _ r _ => by simp [Medium.clocks]⟩
  | cons φ l ih =>
    have hl' : Windows l R := fun ψ hψ => hl ψ (List.mem_cons_of_mem _ hψ)
    have hφ := hl φ List.mem_cons_self
    obtain ⟨K,hK,hk⟩ := ih hl'
    obtain ⟨B,hB,hb⟩ := Window.bounded hφ
    refine ⟨B*C*K,by positivity,fun S v h hw r hr => ?_⟩
    have h₁ := spent_panel hν h hM hR hφ hB.le hb hw hr
    have h₂ := hk S v h hw r hr
    have h₃ := (medium hν v S h.intact.nonneg).spent_nonneg hφ.nonneg hr
    have h₄ := (medium hν v S h.intact.nonneg).clocks_nonneg (fun ψ hψ => (hl' ψ hψ).nonneg) hr
    calc (medium hν v S h.intact.nonneg).clocks (φ :: l) r =
        (medium hν v S h.intact.nonneg).spent φ r * (medium hν v S h.intact.nonneg).clocks l r := rfl
      _ ≤ (B*C*Marked.unitTime (S.panel v) (duration ν p v) r) *
          (K * Marked.unitTime (S.panel v) (duration ν p v) r ^ l.length) :=
        mul_le_mul h₁ h₂ h₄ (h₃.trans h₁)
      _ = _ := by rw [List.length_cons,pow_succ]; ring

/-- The products of clocks from an arbitrary vertex to the panel are paid by its row. -/
theorem load_row (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p) (hp' : p < 3)
    (hM : 16 ≤ M) (hR : R < 16) (hC : 0 ≤ C) (hl : Windows l R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (S : Arrival) (v : ℕ) (h : S.Ready M v),
      Pristine ν S.q (S.panel v) → width ν p v ≤ C * Qualification.amplitude ν (2^v) →
        ∀ σ : ↥S.box → ℝ≥0∞, load S.graph σ
          (l.map (medium hν v S h.intact.nonneg).mark : List (↥S.box → ℝ≥0∞))
          (Adaptive.onPanel S v) S.q ≤ ∑ a, σ a *
            ENNReal.ofReal (K * ∑ b ∈ S.panel v, response S.graph S.q a b) := by
  obtain ⟨K,hK,hk⟩ := clocks_panel (p := p) hν hM hR hC hl
  obtain ⟨A,hA,ha⟩ := Relative.powers hν hp hp' 5 l.length
  refine ⟨K*A,by positivity,fun S v h hpr hw σ => ?_⟩
  set N := medium hν v S h.intact.nonneg
  have hq := h.intact.nonneg
  have hd := duration_pos hν p v
  let Y : Reading ↥S.box := fun r =>
    ENNReal.ofReal (Marked.unitTime (S.panel v) (duration ν p v) r ^ l.length)
  have hY : Measurable Y := ((Marked.measurable_unitTime _ _).pow_const _).ennreal_ofReal
  have h₁ : load S.graph σ (l.map N.mark : List (↥S.box → ℝ≥0∞)) (Adaptive.onPanel S v) S.q ≤
      final S.graph σ [] (Adaptive.onPanel S v) (fun r => ENNReal.ofReal K * Y r) S.q := by
    have h₀ := final_order S.graph (σ := σ) (τ := Adaptive.onPanel S v) (q := S.q) hq
      (l.map N.mark : List (↥S.box → ℝ≥0∞)) (X := fun _ => 1) measurable_const
    rw [final_one S.graph hq] at h₀
    refine h₀.trans (final_mono S.graph hq fun r _ hr => ?_)
    have ht : tally (l.map N.mark : List (↥S.box → ℝ≥0∞)) S.q r = ENNReal.ofReal (N.clocks l r) :=
      N.tally_clocks (fun φ hφ => (hl φ hφ).nonneg) hr
    rw [mul_one,ht,← ENNReal.ofReal_mul hK]
    exact ENNReal.ofReal_le_ofReal (hk S v h hw r hr)
  refine h₁.trans ?_
  have hpts : Relative.points (S.panel v) = Relative.block (Relative.Probe.base S.o v) (5+v) := by
    ext z
    simp only [Relative.points,Finset.mem_image,mem_observedSites]
    exact ⟨fun ⟨y,hy,he⟩ => he ▸ hy,fun hz => ⟨⟨z,h.intact.inside (Bridge.Prediction.region_mono _
      (Nat.mul_le_mul_right _ hM) (Relative.Probe.frame_outside S.o v hz))⟩,hz,rfl⟩⟩
  rw [final_scale S.graph hY,panel_law _ hY,Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have h₂ := ha h.intact.origin hq h.intact.upper hpr hpts (Finset.Subset.refl _)
    (Finset.Subset.refl _) a
  rw [mul_left_comm,mul_assoc K,ENNReal.ofReal_mul hK]
  exact mul_le_mul_right (mul_le_mul_right h₂ _) _

/-- All loads from the active vertex to the panel are bounded. -/
theorem source_bounded (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p) (hp' : p < 3)
    (hM : 16 ≤ M) (hR : R < 16) (hC : 0 ≤ C) (hl : Windows l R) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (S : Arrival) (v : ℕ) (h : S.Ready M v),
      Pristine ν S.q (S.panel v) → width ν p v ≤ C * Qualification.amplitude ν (2^v) →
        load S.graph (fun x => ENNReal.ofReal (active v S x))
          (l.map (medium hν v S h.intact.nonneg).mark : List (↥S.box → ℝ≥0∞))
          (Adaptive.onPanel S v) S.q ≤ K := by
  obtain ⟨K,hK,hk⟩ := load_row hν hp hp' hM hR hC hl
  refine ⟨ENNReal.ofReal K,ENNReal.ofReal_ne_top,fun S v h hpr hw => (hk S v h hpr hw _).trans ?_⟩
  have hrow := h.row_pos
  rw [Finset.sum_eq_single_of_mem S.a (Finset.mem_univ _) fun x _ hx => by
    rw [active,ite_eq_right hx,ENNReal.ofReal_zero,zero_mul],active,ite_eq_left rfl,
    ← ENNReal.ofReal_mul (inv_pos.mpr hrow).le]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  change (S.row v)⁻¹ * (K * S.row v) = K
  field_simp

/-- All loads from a local window to the panel are bounded in the units of the local legs. -/
theorem spot_bounded (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p) (hp' : p < 3)
    (hM : 16 ≤ M) (hR : R < 16) (hC : 0 ≤ C) (hl : Windows l R) (hκ : Window φ R) (D : ℝ) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (S : Arrival) (v : ℕ) (h : S.Ready M v),
      Pristine ν S.q (S.panel v) → width ν p v ≤ C * Qualification.amplitude ν (2^v) →
        boxSum ν (2^v) ≤ D * (((2:ℝ)^v)^3 * axial ν (2^v)) →
          load S.graph (medium hν v S h.intact.nonneg |>.spot φ)
            (l.map (medium hν v S h.intact.nonneg).mark : List (↥S.box → ℝ≥0∞))
            (Adaptive.onPanel S v) S.q ≤ K := by
  obtain ⟨K,hK,hk⟩ := load_row hν hp hp' hM hR hC hl
  obtain ⟨B,hB,hb⟩ := Window.bounded hκ
  refine ⟨ENNReal.ofReal (B*K*(Margin.ceiling*D)),ENNReal.ofReal_ne_top,fun S v h hpr hw hs =>
    (hk S v h hpr hw _).trans ?_⟩
  have hV : (0:ℝ) < ((2:ℝ)^v)^3 := by positivity
  have hU : 0 < axial ν (2^v) := Harmonic.Pair.positive hν .magnetic _
  have hU₂ : 0 < (((2:ℝ)^v)^3)^2 * axial ν (2^v) := mul_pos (pow_pos hV 2) hU
  have hrow (a : ↥S.box) : 0 ≤ ∑ b ∈ S.panel v, response S.graph S.q a b :=
    Finset.sum_nonneg fun _ _ => response_nonneg ..
  have hmag : mag S.graph S.q (S.panel v) ≤ Margin.ceiling * Margin.bulk ν v :=
    Margin.mag_upper hν ((Relative.Probe.frame_outside S.o v).trans ((Bridge.Prediction.region_mono _
      (Nat.mul_le_mul_right _ hM)).trans h.intact.inside)) h.intact.upper
  have hsum : ∑ a : ↥S.box, φ (place v S.o a.val) / ((((2:ℝ)^v)^3)^2 * axial ν (2^v)) *
      (K * ∑ b ∈ S.panel v, response S.graph S.q a b) ≤
        B*K/((((2:ℝ)^v)^3)^2 * axial ν (2^v)) * mag S.graph S.q (S.panel v) := by
    rw [mag,Finset.mul_sum,← Finset.sum_subset (Finset.subset_univ (S.panel v)) fun a _ ha => by
      rw [hκ.outside _ (not_le.mp fun h => ha (place_panel hR h)),zero_div,zero_mul]]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hU₂.le
    have := mul_le_mul_of_nonneg_right (hb (place v S.o a.val)) (mul_nonneg hK (hrow a))
    change _ ≤ B*K*∑ b ∈ S.panel v, response S.graph S.q a b
    linarith only [this]
  have hterm (a : ↥S.box) : (medium hν v S h.intact.nonneg).spot φ a *
      ENNReal.ofReal (K * ∑ b ∈ S.panel v, response S.graph S.q a b) = ENNReal.ofReal
        (φ (place v S.o a.val) / ((((2:ℝ)^v)^3)^2 * axial ν (2^v)) *
          (K * ∑ b ∈ S.panel v, response S.graph S.q a b)) := by
    rw [ENNReal.ofReal_mul (div_nonneg (hκ.nonneg _) hU₂.le)]
    rfl
  simp only [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => mul_nonneg (div_nonneg (hκ.nonneg _) hU₂.le)
    (mul_nonneg hK (hrow a))]
  refine ENNReal.ofReal_le_ofReal (hsum.trans ?_)
  have hc : 0 ≤ Margin.ceiling := Margin.ceiling_pos.le
  calc _ ≤ B*K/((((2:ℝ)^v)^3)^2 * axial ν (2^v)) * (Margin.ceiling *
        (((2:ℝ)^v)^3 * (D * (((2:ℝ)^v)^3 * axial ν (2^v))))) := by
        refine mul_le_mul_of_nonneg_left (hmag.trans (mul_le_mul_of_nonneg_left ?_ hc))
          (by positivity)
        rw [Margin.bulk]
        push_cast
        exact mul_le_mul_of_nonneg_left hs hV.le
    _ = _ := by field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
end
