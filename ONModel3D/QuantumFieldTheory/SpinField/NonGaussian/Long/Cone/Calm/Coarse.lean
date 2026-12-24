module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Volume

/-! The relative volume of the sites of the ball whose window loses half of its
mass, for any window. A mean bound after the complete bridge gives the bound with
clocks on the path at the cost of a square root, and the bound after a prefix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm

open MeasureTheory Filter QFTInfra.Foundation
open Bridge Bridge.Chain Bridge.Chain.Marks
open Threshold
open Budget (dyadicLog IsRecord)
open Height.Wave (Space)
open State (Window Arrival place)
open Relative (Pristine duration duration_pos)
open Relative.Probe (frame frame_outside frame_mem lifted_points points_card)
open NearLeg (width)
open Adaptive (bad ring)
open Bridge.Prediction (mem_observedSites region region_mono mem_region)
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
open scoped ENNReal Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {M : ℕ} {ρ p C : ℝ} {l : List (Space → ℝ)}

/-- The sites of the ball of radius ρ whose window W loses half of its mass. -/
def coarse (S : Arrival) (v : ℕ) (W : ↥S.box → Finset ↥S.box) (ρ : ℝ) (r : ↥S.box → ℝ) : Set ↥S.box :=
  {y | ‖place v S.o y.val‖ ≤ ρ ∧ y ∈ bad S.graph W S.q r}

theorem coarse_seen (S : Arrival) (v : ℕ) (W : ↥S.box → Finset ↥S.box) (ρ : ℝ) :
    Seen (coarse S v W ρ) := fun y =>
  (MeasurableSet.const _).inter (Adaptive.bad_seen S.graph _ S.q y)

theorem coarse_mono {S : Arrival} {v : ℕ} {W : ↥S.box → Finset ↥S.box} {r s : ↥S.box → ℝ} (h : s ≤ r) :
    coarse S v W ρ r ⊆ coarse S v W ρ s := fun _ hy => ⟨hy.1,Adaptive.bad_mono S.graph h hy.2⟩

/-- A mean bound for the number of bad sites gives the mean relative volume. -/
theorem coarse_mean (hν : IsFreeBoundaryState betaChi ν) (hM : 16 ≤ M) (hρ : ρ < 16) {S : Arrival}
    {v : ℕ} (h : S.Ready M v) {W : ↥S.box → Finset ↥S.box} {K : ℝ}
    (hk : ∀ a : ↥S.box, ∑ b ∈ S.panel v, ∫ t, (((Finset.univ.filter fun y : ↥S.box =>
      ‖place v S.o y.val‖ ≤ ρ).filter fun x => x ∈ bad S.graph W S.q (t 0)).card:ℝ)
        ∂Marked.law S.graph S.q a b ≤ K * ((2:ℝ)^v)^3 * ∑ x ∈ S.panel v, response S.graph S.q a x)
    (σ : ↥S.box → ℝ≥0∞) :
    final S.graph σ [] (Adaptive.onPanel S v)
      (fun r => (medium hν v S h.intact.nonneg).size (coarse S v W ρ r)) S.q ≤
        ∑ a, σ a * ENNReal.ofReal (K * ∑ b ∈ S.panel v, response S.graph S.q a b) := by
  set N := medium hν v S h.intact.nonneg
  have hf : frame S.o v ⊆ S.box := (frame_outside S.o v).trans
    ((region_mono _ (Nat.mul_le_mul_right _ hM)).trans h.intact.inside)
  have hV : (0:ℝ) < ((2:ℝ)^v)^3 := by positivity
  let D : Finset ↥S.box := Finset.univ.filter fun y => ‖place v S.o y.val‖ ≤ ρ
  have hD : D ⊆ S.panel v := fun y hy => place_panel hρ (Finset.mem_filter.mp hy).2
  have hm := size_measurable N (coarse_seen S v W ρ)
  have hs (r : ↥S.box → ℝ) : N.size (coarse S v W ρ r) = ENNReal.ofReal
      (((D.filter fun x => x ∈ bad S.graph W S.q r).card:ℝ) / ((2:ℝ)^v)^3) := by
    rw [size_card N D _ fun y (hy : y ∈ coarse S v W ρ r) =>
      Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ y,hy.1⟩)]
    have he : (D.filter fun y => y ∈ coarse S v W ρ r) =
        D.filter fun x => x ∈ bad S.graph W S.q r := by
      ext y
      simp only [Finset.mem_filter]
      exact and_congr_right fun hy => ⟨fun h => h.2,fun h => ⟨(Finset.mem_filter.mp hy).2,h⟩⟩
    rw [he]
  rw [panel_law _ hm]
  refine Finset.sum_le_sum fun a _ => mul_le_mul_right ?_ _
  have hbd := hk a
  have hI (b : ↥S.box) : Marked.total S.graph S.q a b (fun r => N.size (coarse S v W ρ r)) =
      ENNReal.ofReal ((∫ t, ((D.filter fun x => x ∈ bad S.graph W S.q (t 0)).card:ℝ)
        ∂Marked.law S.graph S.q a b) / ((2:ℝ)^v)^3) := by
    have hfin := Marked.law_finite S.graph a b h.intact.nonneg
    have hcm : Measurable fun r : ↥S.box → ℝ =>
        ((D.filter fun x => x ∈ bad S.graph W S.q r).card:ℝ) := by
      simp only [Finset.card_filter,Nat.cast_sum]
      refine Finset.measurable_sum _ fun x _ => ?_
      have : (fun r : ↥S.box → ℝ => ((if x ∈ bad S.graph W S.q r then 1 else 0 : ℕ):ℝ)) =
          fun r => if x ∈ bad S.graph W S.q r then (1:ℝ) else 0 := by
        funext r
        split_ifs <;> simp
      rw [this]
      exact Measurable.ite (Adaptive.bad_seen S.graph _ S.q x) measurable_const measurable_const
    have hi : Integrable (fun t : History ↥S.box =>
        ((D.filter fun x => x ∈ bad S.graph W S.q (t 0)).card:ℝ)) (Marked.law S.graph S.q a b) :=
      Integrable.of_bound (hcm.comp (measurable_pi_apply 0)).aestronglyMeasurable D.card
        (.of_forall fun t => by
          rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
          exact Nat.cast_le.mpr (Finset.card_filter_le ..))
    rw [Marked.law_total _ _ _ _ hm,← integral_div,ofReal_integral_eq_lintegral_ofReal (hi.div_const _)
      (.of_forall fun t => by positivity)]
    exact lintegral_congr fun t => hs (t 0)
  refine (Finset.sum_congr rfl fun b _ => hI b).trans_le ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun b _ => div_nonneg (integral_nonneg fun _ => Nat.cast_nonneg _) hV.le,
    ← Finset.sum_div]
  refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ hV).mpr (hbd.trans_eq ?_))
  ring


/-- Clocks on the path cost the square root of the mean. -/
theorem coarse_tally (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p) (hp' : p < 3) (hM : 16 ≤ M)
    (hρ : ρ < 16) (hC : 0 ≤ C) (hl : Windows l ρ) : ∃ B : ℝ, 0 ≤ B ∧
      ∀ (S : Arrival) (v : ℕ) (h : S.Ready M v), Pristine ν S.q (S.panel v) →
        width ν p v ≤ C * Qualification.amplitude ν (2^v) → ∀ (W : ↥S.box → Finset ↥S.box) {A ε : ℝ},
          0 ≤ A → 0 < ε → (∀ σ : ↥S.box → ℝ≥0∞, final S.graph σ [] (Adaptive.onPanel S v)
            (fun r => (medium hν v S h.intact.nonneg).size (coarse S v W ρ r)) S.q ≤
              ∑ a, σ a * ENNReal.ofReal (A * ε * ∑ b ∈ S.panel v, response S.graph S.q a b)) →
          ∀ σ : ↥S.box → ℝ≥0∞, final S.graph σ [] (Adaptive.onPanel S v)
            (fun r => tally (l.map (medium hν v S h.intact.nonneg).mark : List (↥S.box → ℝ≥0∞)) S.q r *
              (medium hν v S h.intact.nonneg).size (coarse S v W ρ r)) S.q ≤
            ∑ a, σ a * ENNReal.ofReal ((B+32^3*A) * Real.sqrt ε *
              ∑ b ∈ S.panel v, response S.graph S.q a b) := by
  obtain ⟨B,hB,hb⟩ := tally_row (p := p) (C := C) (l := l ++ l) hν hp hp' hM hρ hC
    fun φ hφ => (List.mem_append.mp hφ).elim (hl φ) (hl φ)
  refine ⟨B,hB,fun S v h hpr hw W A ε hA hε hmean σ => ?_⟩
  set N := medium hν v S h.intact.nonneg
  set L : List (↥S.box → ℝ≥0∞) := l.map N.mark
  let x : ℝ := Real.sqrt ε
  have hx : 0 < x := Real.sqrt_pos.mpr hε
  have hxx : x*x = ε := Real.mul_self_sqrt hε.le
  have hq := h.intact.nonneg
  have hm := size_measurable N (coarse_seen S v W ρ)
  have ht := measurable_tally (L ++ L) S.q
  have hcap (r : ↥S.box → ℝ) : N.size (coarse S v W ρ r) ≤ ENNReal.ofReal (32^3) := by
    have hf : frame S.o v ⊆ S.box := (frame_outside S.o v).trans
      ((region_mono _ (Nat.mul_le_mul_right _ hM)).trans h.intact.inside)
    rw [size_card N (S.panel v) _ fun y (hy : y ∈ coarse S v W ρ r) =>
      Finset.mem_coe.mpr (place_panel hρ hy.1)]
    refine ENNReal.ofReal_le_ofReal ?_
    change _ / ((2:ℝ)^v)^3 ≤ _
    rw [div_le_iff₀ (by positivity)]
    refine (Nat.cast_le.mpr (Finset.card_filter_le ..)).trans_eq ?_
    rw [← points_card,lifted_points hf]
    exact Adaptive.frame_count S.o v
  have h₁ := hb S v h hpr hw σ
  rw [List.map_append] at h₁
  have h₂ := hmean σ
  have h₀ : final S.graph σ [] (Adaptive.onPanel S v) (fun r => tally L S.q r * N.size (coarse S v W ρ r)) S.q ≤
      ENNReal.ofReal x * final S.graph σ [] (Adaptive.onPanel S v) (tally (L ++ L) S.q) S.q +
        ENNReal.ofReal (x⁻¹*32^3) * final S.graph σ [] (Adaptive.onPanel S v)
          (fun r => N.size (coarse S v W ρ r)) S.q := by
    rw [← final_scale S.graph ht,← final_scale S.graph hm,← final_add S.graph (ht.const_mul _)]
    refine final_mono S.graph hq fun r _ _ => ?_
    refine (mul_split _ _ (ENNReal.ofReal_pos.mpr hx).ne' ENNReal.ofReal_ne_top).trans ?_
    rw [tally_append,← ENNReal.ofReal_inv_of_pos hx,ENNReal.ofReal_mul (by positivity),mul_assoc]
    gcongr
    exact hcap r
  refine h₀.trans ((add_le_add (mul_le_mul_right h₁ _) (mul_le_mul_right h₂ _)).trans ?_)
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  have hr : 0 ≤ ∑ b ∈ S.panel v, response S.graph S.q a b := Finset.sum_nonneg fun _ _ => response_nonneg ..
  rw [mul_left_comm,mul_left_comm _ (σ a),← mul_add,← ENNReal.ofReal_mul hx.le,
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine mul_le_mul_right (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) _
  rw [show A * ε = A * (x*x) by rw [hxx]]
  change x*(B*_) + x⁻¹*32^3*(A*(x*x)*_) = (B+32^3*A)*x*_
  field_simp

/-- The mean relative volume after a prefix. -/
theorem coarse_prefix (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p) (hp' : p < 3) (hM : 16 ≤ M)
    (hρ : ρ < 16) (hC : 0 ≤ C) (hl : Windows l ρ) : ∃ B : ℝ, 0 ≤ B ∧
      ∀ (S : Arrival) (v : ℕ) (h : S.Ready M v), Pristine ν S.q (S.panel v) →
        width ν p v ≤ C * Qualification.amplitude ν (2^v) → ∀ (W : ↥S.box → Finset ↥S.box) {A ε : ℝ},
          0 ≤ A → 0 < ε → (∀ σ : ↥S.box → ℝ≥0∞, final S.graph σ [] (Adaptive.onPanel S v)
            (fun r => (medium hν v S h.intact.nonneg).size (coarse S v W ρ r)) S.q ≤
              ∑ a, σ a * ENNReal.ofReal (A * ε * ∑ b ∈ S.panel v, response S.graph S.q a b)) →
          ∀ σ : ↥S.box → ℝ≥0∞, mass S.graph σ
            (l.map (medium hν v S h.intact.nonneg).mark : List (↥S.box → ℝ≥0∞))
              (fun u r => (medium hν v S h.intact.nonneg).size (coarse S v W ρ r) *
                leg S.graph (Adaptive.onPanel S v) u r) S.q ≤
            ∑ a, σ a * ENNReal.ofReal ((B+32^3*A) * Real.sqrt ε *
              ∑ b ∈ S.panel v, response S.graph S.q a b) := by
  obtain ⟨B,hB,hb⟩ := coarse_tally (ρ := ρ) hν hp hp' hM hρ hC hl
  refine ⟨B,hB,fun S v h hpr hw W A ε hA hε hmean σ => ?_⟩
  let N := medium hν v S h.intact.nonneg
  refine (mass_final S.graph h.intact.nonneg fun r s _ hs _ => size_mono N (coarse_mono hs)).trans ?_
  exact (final_order S.graph h.intact.nonneg _ (size_measurable N (coarse_seen S v W ρ))).trans
    (hb S v h hpr hw W hA hε hmean σ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm
end
