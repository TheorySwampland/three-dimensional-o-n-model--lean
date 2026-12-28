module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm.Price
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Volume

/-!
# Prefix clocks and bad windows of an arrival graph

A bound for the mean number of bad sites on each terminal row
controls the corresponding volume. Inserting a fixed list of
clocks costs a square root, uniformly over all initial weights.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm

open MeasureTheory Filter QFTInfra.Foundation NonGaussian Bridge Bridge.Chain Bridge.Chain.Marks
open Height.Wave (Space)
open Long.Cone.State (Window place)
open Relative (duration duration_pos)
open NearLeg (width)
open Adaptive (bad)
open Long.Cone.Order (Windows Medium final final_scale final_mono tally measurable_tally
  final_add tally_append Seen mul_split)
open Long.Cone.Calm (size_card size_measurable)
open Arrival
open scoped ENNReal Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {M : ℕ} {ρ p C : ℝ} {l : List (Space → ℝ)}

theorem tally_row (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p) (hp' : p < 3)
    (hM : 16 ≤ M) (hρ : ρ < 16) (hC : 0 ≤ C) (hl : Windows l ρ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (S : Arrival) (v : ℕ) (h : S.Ready M v),
      Local.Interior ν S v (Local.allowance hν hp hp' v) → l.length ≤ v → width ν p v ≤ C * Qualification.amplitude ν (2^v) →
        ∀ σ : S.I → ℝ≥0∞, final S.graph σ [] (onPanel S v)
          (tally (l.map (medium hν v S h.nonneg).mark : List (S.I → ℝ≥0∞)) S.q) S.q ≤
            ∑ a, σ a * ENNReal.ofReal (K * ∑ b ∈ S.panel v, response S.graph S.q a b) := by
  obtain ⟨K,hK,hk⟩ := Local.clocks_panel (p := p) hν hM hρ hC hl
  let A := (Margin.powers hν hp hp' 5 l.length).choose
  have hA : 0 < A := (Margin.powers hν hp hp' 5 l.length).choose_spec.1
  refine ⟨K*A,by positivity,fun S v h hpr hlv hw σ => ?_⟩
  set N := medium hν v S h.nonneg
  have hq := h.nonneg
  let Y : Reading S.I := fun r =>
    ENNReal.ofReal (Marked.unitTime (S.panel v) (duration ν p v) r ^ l.length)
  have hY : Measurable Y := ((Marked.measurable_unitTime _ _).pow_const _).ennreal_ofReal
  have h₁ : final S.graph σ [] (onPanel S v)
      (tally (l.map N.mark : List (S.I → ℝ≥0∞)) S.q) S.q ≤
      final S.graph σ [] (onPanel S v) (fun r => ENNReal.ofReal K * Y r) S.q := by
    refine final_mono S.graph hq fun r _ hr => ?_
    have ht : tally (l.map N.mark : List (S.I → ℝ≥0∞)) S.q r = ENNReal.ofReal (N.clocks l r) :=
      N.tally_clocks (fun φ hφ => (hl φ hφ).nonneg) hr
    rw [ht,← ENNReal.ofReal_mul hK]
    exact ENNReal.ofReal_le_ofReal (hk S v h hw r hr)
  refine h₁.trans ?_
  have hδ := Local.allowance_pos hν hp hp' v
  have hkδ := (Local.exists_allowance hν hp hp' v).choose_spec.2.2 l.length hlv
  rw [final_scale S.graph hY,panel_law _ hY,Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have h₂ := ((Margin.powers hν hp hp' 5 l.length).choose_spec.2 v).choose_spec.2
    S.graph (q := S.q) (D := S.panel v) (T := S.panel v)
    (Y := S.panel v) S.loc S.P (o := Relative.Probe.base S.o v) hq h.upper
    (fun x hx => h.right x (panel_subset hM hx)) (fun x hx => h.clock x (panel_subset hM hx))
    (hpr.mono hδ hkδ) (h.panel_eq hM) (Finset.Subset.refl _) (Finset.Subset.refl _) a
  rw [mul_left_comm,mul_assoc K,ENNReal.ofReal_mul hK]
  exact mul_le_mul_right (mul_le_mul_right h₂ _) _



/-- The sites of the ball of radius ρ whose window W loses half of its mass. -/
def coarse (S : Arrival) (v : ℕ) (W : S.I → Finset S.I) (ρ : ℝ) (r : S.I → ℝ) : Set S.I :=
  {y | ‖place v S.o (S.loc y)‖ ≤ ρ ∧ y ∈ bad S.graph W S.q r}

theorem coarse_seen (S : Arrival) (v : ℕ) (W : S.I → Finset S.I) (ρ : ℝ) :
    Seen (coarse S v W ρ) := fun y =>
  (MeasurableSet.const _).inter (Adaptive.bad_seen S.graph _ S.q y)

theorem coarse_mono {S : Arrival} {v : ℕ} {W : S.I → Finset S.I} {r s : S.I → ℝ} (h : s ≤ r) :
    coarse S v W ρ r ⊆ coarse S v W ρ s := fun _ hy => ⟨hy.1,Adaptive.bad_mono S.graph h hy.2⟩

/-- A mean bound for the number of bad sites gives the mean relative volume. -/
theorem coarse_mean (hν : IsFreeBoundaryState betaChi ν) (_hM : 16 ≤ M) (_hρ : ρ < 16) {S : Arrival}
    {v : ℕ} (h : S.Ready M v) {W : S.I → Finset S.I} {K : ℝ}
    (hk : ∀ a : S.I, ∑ b ∈ S.panel v, ∫ t, (((Finset.univ.filter fun y : S.I =>
      ‖place v S.o (S.loc y)‖ ≤ ρ).filter fun x => x ∈ bad S.graph W S.q (t 0)).card:ℝ)
        ∂Marked.law S.graph S.q a b ≤ K * ((2:ℝ)^v)^3 * ∑ x ∈ S.panel v, response S.graph S.q a x)
    (σ : S.I → ℝ≥0∞) :
    final S.graph σ [] (onPanel S v)
      (fun r => (medium hν v S h.nonneg).size (coarse S v W ρ r)) S.q ≤
        ∑ a, σ a * ENNReal.ofReal (K * ∑ b ∈ S.panel v, response S.graph S.q a b) := by
  set N := medium hν v S h.nonneg
  have hV : (0:ℝ) < ((2:ℝ)^v)^3 := by positivity
  let D : Finset S.I := Finset.univ.filter fun y => ‖place v S.o (S.loc y)‖ ≤ ρ
  have hm := size_measurable N (coarse_seen S v W ρ)
  have hs (r : S.I → ℝ) : N.size (coarse S v W ρ r) = ENNReal.ofReal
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
  have hI (b : S.I) : Marked.total S.graph S.q a b (fun r => N.size (coarse S v W ρ r)) =
      ENNReal.ofReal ((∫ t, ((D.filter fun x => x ∈ bad S.graph W S.q (t 0)).card:ℝ)
        ∂Marked.law S.graph S.q a b) / ((2:ℝ)^v)^3) := by
    have hfin := Marked.law_finite S.graph a b h.nonneg
    have hcm : Measurable fun r : S.I → ℝ =>
        ((D.filter fun x => x ∈ bad S.graph W S.q r).card:ℝ) := by
      simp only [Finset.card_filter,Nat.cast_sum]
      refine Finset.measurable_sum _ fun x _ => ?_
      have : (fun r : S.I → ℝ => ((if x ∈ bad S.graph W S.q r then 1 else 0 : ℕ):ℝ)) =
          fun r => if x ∈ bad S.graph W S.q r then (1:ℝ) else 0 := by
        funext r
        split_ifs <;> simp
      rw [this]
      exact Measurable.ite (Adaptive.bad_seen S.graph _ S.q x) measurable_const measurable_const
    have hi : Integrable (fun t : History S.I =>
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
      ∀ (S : Arrival) (v : ℕ) (h : S.Ready M v), Local.Interior ν S v (Local.allowance hν hp hp' v) → 2*l.length ≤ v →
        width ν p v ≤ C * Qualification.amplitude ν (2^v) → ∀ (W : S.I → Finset S.I) {A ε : ℝ},
          0 ≤ A → 0 < ε → (∀ σ : S.I → ℝ≥0∞, final S.graph σ [] (onPanel S v)
            (fun r => (medium hν v S h.nonneg).size (coarse S v W ρ r)) S.q ≤
              ∑ a, σ a * ENNReal.ofReal (A * ε * ∑ b ∈ S.panel v, response S.graph S.q a b)) →
          ∀ σ : S.I → ℝ≥0∞, final S.graph σ [] (onPanel S v)
            (fun r => tally (l.map (medium hν v S h.nonneg).mark : List (S.I → ℝ≥0∞)) S.q r *
              (medium hν v S h.nonneg).size (coarse S v W ρ r)) S.q ≤
            ∑ a, σ a * ENNReal.ofReal ((B+32^3*A) * Real.sqrt ε *
              ∑ b ∈ S.panel v, response S.graph S.q a b) := by
  obtain ⟨B,hB,hb⟩ := tally_row (p := p) (C := C) (l := l ++ l) hν hp hp' hM hρ hC
    fun φ hφ => (List.mem_append.mp hφ).elim (hl φ) (hl φ)
  refine ⟨B,hB,fun S v h hpr hlv hw W A ε hA hε hmean σ => ?_⟩
  set N := medium hν v S h.nonneg
  set L : List (S.I → ℝ≥0∞) := l.map N.mark
  let x : ℝ := Real.sqrt ε
  have hx : 0 < x := Real.sqrt_pos.mpr hε
  have hxx : x*x = ε := Real.mul_self_sqrt hε.le
  have hq := h.nonneg
  have hm := size_measurable N (coarse_seen S v W ρ)
  have ht := measurable_tally (L ++ L) S.q
  have hcap (r : S.I → ℝ) : N.size (coarse S v W ρ r) ≤ ENNReal.ofReal (32^3) := by
    rw [size_card N (S.panel v) _ fun y (hy : y ∈ coarse S v W ρ r) =>
      Finset.mem_coe.mpr (place_panel hρ hy.1)]
    refine ENNReal.ofReal_le_ofReal ?_
    change _ / ((2:ℝ)^v)^3 ≤ _
    rw [div_le_iff₀ (by positivity)]
    refine (Nat.cast_le.mpr (Finset.card_filter_le ..)).trans_eq ?_
    exact panel_card hM h
  have h₁ := hb S v h hpr (by rw [List.length_append]; omega) hw σ
  rw [List.map_append] at h₁
  have h₂ := hmean σ
  have h₀ : final S.graph σ [] (onPanel S v) (fun r => tally L S.q r * N.size (coarse S v W ρ r)) S.q ≤
      ENNReal.ofReal x * final S.graph σ [] (onPanel S v) (tally (L ++ L) S.q) S.q +
        ENNReal.ofReal (x⁻¹*32^3) * final S.graph σ [] (onPanel S v)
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm
end
