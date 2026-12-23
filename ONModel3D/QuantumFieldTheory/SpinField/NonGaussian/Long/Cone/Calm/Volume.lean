module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.VolumeMean
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Site
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Source

/-! The mean relative volume of the sites of an arrival state whose rings lose half of their mass. After the complete bridge it is a power of the relative size of the ring, and clocks on the path cost one half of the exponent. The same bound holds after a prefix. -/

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

/-- The sites of the ball of radius ρ whose dyadic rings lose half of their mass. -/
def rough (S : Arrival) (v i : ℕ) (ρ : ℝ) (r : ↥S.box → ℝ) : Set ↥S.box :=
  {y | ‖place v S.o y.val‖ ≤ ρ ∧ y ∈ bad S.graph (ring S.box i) S.q r}

theorem rough_seen (S : Arrival) (v i : ℕ) (ρ : ℝ) : Seen (rough S v i ρ) := fun y =>
  (MeasurableSet.const _).inter (Adaptive.bad_seen S.graph _ S.q y)

theorem rough_mono {S : Arrival} {v i : ℕ} {r s : ↥S.box → ℝ} (h : s ≤ r) :
    rough S v i ρ r ⊆ rough S v i ρ s := fun _ hy => ⟨hy.1,Adaptive.bad_mono S.graph h hy.2⟩

section
variable (N : Medium)

theorem size_mono {A B : Set N.I} (h : A ⊆ B) : N.size A ≤ N.size B :=
  Finset.sum_le_sum fun _ _ => Set.indicator_le_indicator_of_subset h (fun _ => zero_le) _

theorem size_measurable {B : (N.I → ℝ) → Set N.I} (hB : Seen B) : Measurable fun r => N.size (B r) :=
  Finset.measurable_sum _ fun y _ => measurable_indicator hB (fun _ => measurable_const) y

/-- The relative volume of a part of a finite set. -/
theorem size_card (D : Finset N.I) (A : Set N.I) (h : A ⊆ D) :
    N.size A = ENNReal.ofReal (((D.filter fun y => y ∈ A).card:ℝ) / N.volume) := by
  have he : N.size A = ∑ y ∈ D.filter (fun y => y ∈ A), ENNReal.ofReal (1/N.volume) := by
    rw [Finset.sum_filter,Medium.size,← Finset.sum_subset (Finset.subset_univ D) fun y _ hy =>
      Set.indicator_of_notMem (fun hn => hy (h hn)) _]
    exact Finset.sum_congr rfl fun y _ => by rw [Set.indicator_apply]
  rw [he,Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    mul_one_div]
end

/-- The clocks of a list on the complete path to the panel, for every start weight. -/
theorem tally_row (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p) (hp' : p < 3)
    (hM : 16 ≤ M) (hρ : ρ < 16) (hC : 0 ≤ C) (hl : Windows l ρ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (S : Arrival) (v : ℕ) (h : S.Ready M v),
      Pristine ν S.q (S.panel v) → width ν p v ≤ C * Qualification.amplitude ν (2^v) →
        ∀ σ : ↥S.box → ℝ≥0∞, final S.graph σ [] (Adaptive.onPanel S v)
          (tally (l.map (medium hν v S h.intact.nonneg).mark : List (↥S.box → ℝ≥0∞)) S.q) S.q ≤
            ∑ a, σ a * ENNReal.ofReal (K * ∑ b ∈ S.panel v, response S.graph S.q a b) := by
  obtain ⟨K,hK,hk⟩ := clocks_panel (p := p) hν hM hρ hC hl
  obtain ⟨A,hA,ha⟩ := Relative.powers hν hp hp' 5 l.length
  refine ⟨K*A,by positivity,fun S v h hpr hw σ => ?_⟩
  set N := medium hν v S h.intact.nonneg
  have hq := h.intact.nonneg
  let Y : Reading ↥S.box := fun r =>
    ENNReal.ofReal (Marked.unitTime (S.panel v) (duration ν p v) r ^ l.length)
  have hY : Measurable Y := ((Marked.measurable_unitTime _ _).pow_const _).ennreal_ofReal
  have h₁ : final S.graph σ [] (Adaptive.onPanel S v)
      (tally (l.map N.mark : List (↥S.box → ℝ≥0∞)) S.q) S.q ≤
      final S.graph σ [] (Adaptive.onPanel S v) (fun r => ENNReal.ofReal K * Y r) S.q := by
    refine final_mono S.graph hq fun r _ hr => ?_
    have ht : tally (l.map N.mark : List (↥S.box → ℝ≥0∞)) S.q r = ENNReal.ofReal (N.clocks l r) :=
      N.tally_clocks (fun φ hφ => (hl φ hφ).nonneg) hr
    rw [ht,← ENNReal.ofReal_mul hK]
    exact ENNReal.ofReal_le_ofReal (hk S v h hw r hr)
  refine h₁.trans ?_
  have hpts : Relative.points (S.panel v) = Relative.block (Relative.Probe.base S.o v) (5+v) :=
    lifted_points ((frame_outside S.o v).trans ((region_mono _ (Nat.mul_le_mul_right _ hM)).trans
      h.intact.inside))
  rw [final_scale S.graph hY,panel_law _ hY,Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have h₂ := ha h.intact.origin hq h.intact.upper hpr hpts (Finset.Subset.refl _)
    (Finset.Subset.refl _) a
  rw [mul_left_comm,mul_assoc K,ENNReal.ofReal_mul hK]
  exact mul_le_mul_right (mul_le_mul_right h₂ _) _

/-- The mean relative volume of the rough sites after the complete path. -/
theorem rough_mean (hν : IsFreeBoundaryState betaChi ν) (hM : 16 ≤ M) (hρ : ρ < 16) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ (S : Arrival) (v i : ℕ) (h : S.Ready M v),
      Pristine ν S.q (S.panel v) → 3 ≤ v → IsRecord (dyadicLog (boxSum ν)) (5/6) v → 12*2^i ≤ 2^v →
        2*(2:ℝ)^i < (16-ρ)*2^v → ∀ σ : ↥S.box → ℝ≥0∞,
          final S.graph σ [] (Adaptive.onPanel S v)
            (fun r => (medium hν v S h.intact.nonneg).size (rough S v i ρ r)) S.q ≤
              ∑ a, σ a * ENNReal.ofReal (K * ((2:ℝ)^i/2^v)^c * ∑ b ∈ S.panel v, response S.graph S.q a b) := by
  obtain ⟨c,K,hc,hK,hk⟩ := Adaptive.bad_mean hν
  refine ⟨c,K,hc,hK,fun S v i h hpr hv hrec hi hin σ => ?_⟩
  set N := medium hν v S h.intact.nonneg
  have hf : frame S.o v ⊆ S.box := (frame_outside S.o v).trans
    ((region_mono _ (Nat.mul_le_mul_right _ hM)).trans h.intact.inside)
  have hV : (0:ℝ) < ((2:ℝ)^v)^3 := by positivity
  let D : Finset ↥S.box := Finset.univ.filter fun y => ‖place v S.o y.val‖ ≤ ρ
  have hD : D ⊆ S.panel v := fun y hy => place_panel hρ (Finset.mem_filter.mp hy).2
  have hreg (x : ↥S.box) (hx : x ∈ D) : region x.val (2*2^i) ⊆ frame S.o v := by
    intro z hz
    rw [frame_mem]
    intro j
    have hp : (0:ℝ) < 2^v := by positivity
    have h₁ : |((x.val j - S.o j : ℤ):ℝ)| ≤ ρ*2^v := by
      have h := (PiLp.norm_apply_le (place v S.o x.val) j).trans (Finset.mem_filter.mp hx).2
      have he : place v S.o x.val j = ((x.val j - S.o j : ℤ):ℝ)/(2:ℝ)^v := by
        rw [Arrival.place_flat]
        rfl
      rwa [he,Real.norm_eq_abs,abs_div,abs_of_pos hp,div_le_iff₀ hp] at h
    have h₂ : |((z j - x.val j : ℤ):ℝ)| ≤ 2*(2:ℝ)^i := by
      have := (norm_le_pi_norm (z - x.val) j).trans (Critical.mem_box_norm.mp (mem_region.mp hz))
      rw [Pi.sub_apply,Int.norm_eq_abs] at this
      exact this.trans_eq (by push_cast; ring)
    have h₃ : |((z j - S.o j : ℤ):ℝ)| < 16*2^v := by
      have : ((z j - S.o j : ℤ):ℝ) = ((z j - x.val j : ℤ):ℝ) + ((x.val j - S.o j : ℤ):ℝ) := by push_cast; ring
      rw [this]
      refine (abs_add_le _ _).trans_lt ?_
      linarith only [h₁,h₂,hin]
    have h₄ := abs_lt.mp h₃
    constructor
    · exact_mod_cast h₄.1.le
    · exact_mod_cast h₄.2
  have hm := size_measurable N (rough_seen S v i ρ)
  have hs (r : ↥S.box → ℝ) : N.size (rough S v i ρ r) = ENNReal.ofReal
      (((D.filter fun x => x ∈ bad S.graph (ring S.box i) S.q r).card:ℝ) / ((2:ℝ)^v)^3) := by
    rw [size_card N D _ fun y (hy : y ∈ rough S v i ρ r) =>
      Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ y,hy.1⟩)]
    have he : (D.filter fun y => y ∈ rough S v i ρ r) =
        D.filter fun x => x ∈ bad S.graph (ring S.box i) S.q r := by
      ext y
      simp only [Finset.mem_filter]
      exact and_congr_right fun hy => ⟨fun h => h.2,fun h => ⟨(Finset.mem_filter.mp hy).2,h⟩⟩
    rw [he]
  rw [panel_law _ hm]
  refine Finset.sum_le_sum fun a _ => mul_le_mul_right ?_ _
  have hbd := hk h.intact.nonneg h.intact.upper hf hpr hv hrec hi hD hreg a
  have hI (b : ↥S.box) : Marked.total S.graph S.q a b (fun r => N.size (rough S v i ρ r)) =
      ENNReal.ofReal ((∫ t, ((D.filter fun x => x ∈ bad S.graph (ring S.box i) S.q (t 0)).card:ℝ)
        ∂Marked.law S.graph S.q a b) / ((2:ℝ)^v)^3) := by
    have hfin := Marked.law_finite S.graph a b h.intact.nonneg
    have hcm : Measurable fun r : ↥S.box → ℝ =>
        ((D.filter fun x => x ∈ bad S.graph (ring S.box i) S.q r).card:ℝ) := by
      simp only [Finset.card_filter,Nat.cast_sum]
      refine Finset.measurable_sum _ fun x _ => ?_
      have : (fun r : ↥S.box → ℝ => ((if x ∈ bad S.graph (ring S.box i) S.q r then 1 else 0 : ℕ):ℝ)) =
          fun r => if x ∈ bad S.graph (ring S.box i) S.q r then (1:ℝ) else 0 := by
        funext r
        split_ifs <;> simp
      rw [this]
      exact Measurable.ite (Adaptive.bad_seen S.graph _ S.q x) measurable_const measurable_const
    have hi : Integrable (fun t : History ↥S.box =>
        ((D.filter fun x => x ∈ bad S.graph (ring S.box i) S.q (t 0)).card:ℝ)) (Marked.law S.graph S.q a b) :=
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

/-- Clocks on the path cost one half of the exponent. -/
theorem rough_tally (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p) (hp' : p < 3) (hM : 16 ≤ M)
    (hρ : ρ < 16) (hC : 0 ≤ C) : ∃ c : ℝ, 0 < c ∧ ∀ l, Windows l ρ → ∃ K : ℝ, 0 < K ∧
      ∀ (S : Arrival) (v i : ℕ) (h : S.Ready M v), Pristine ν S.q (S.panel v) → 3 ≤ v →
        IsRecord (dyadicLog (boxSum ν)) (5/6) v → width ν p v ≤ C * Qualification.amplitude ν (2^v) →
          12*2^i ≤ 2^v → 2*(2:ℝ)^i < (16-ρ)*2^v → ∀ σ : ↥S.box → ℝ≥0∞,
            final S.graph σ [] (Adaptive.onPanel S v)
              (fun r => tally (l.map (medium hν v S h.intact.nonneg).mark : List (↥S.box → ℝ≥0∞)) S.q r *
                (medium hν v S h.intact.nonneg).size (rough S v i ρ r)) S.q ≤
              ∑ a, σ a * ENNReal.ofReal (K * ((2:ℝ)^i/2^v)^c * ∑ b ∈ S.panel v, response S.graph S.q a b) := by
  obtain ⟨c,A,hc,hA,ha⟩ := rough_mean (ρ := ρ) hν hM hρ
  refine ⟨c/2,by positivity,fun l hl => ?_⟩
  obtain ⟨B,hB,hb⟩ := tally_row (p := p) (C := C) (l := l ++ l) hν hp hp' hM hρ hC
    fun φ hφ => (List.mem_append.mp hφ).elim (hl φ) (hl φ)
  refine ⟨B+32^3*A,by positivity,fun S v i h hpr hv hrec hw hi hin σ => ?_⟩
  set N := medium hν v S h.intact.nonneg
  set L : List (↥S.box → ℝ≥0∞) := l.map N.mark
  let x : ℝ := ((2:ℝ)^i/2^v)^(c/2)
  have hx : 0 < x := by positivity
  have hxx : x*x = ((2:ℝ)^i/2^v)^c := by
    rw [← Real.rpow_add (by positivity)]
    congr 1
    ring
  have hq := h.intact.nonneg
  have hm := size_measurable N (rough_seen S v i ρ)
  have ht := measurable_tally (L ++ L) S.q
  have hcap (r : ↥S.box → ℝ) : N.size (rough S v i ρ r) ≤ ENNReal.ofReal (32^3) := by
    have hf : frame S.o v ⊆ S.box := (frame_outside S.o v).trans
      ((region_mono _ (Nat.mul_le_mul_right _ hM)).trans h.intact.inside)
    rw [size_card N (S.panel v) _ fun y (hy : y ∈ rough S v i ρ r) =>
      Finset.mem_coe.mpr (place_panel hρ hy.1)]
    refine ENNReal.ofReal_le_ofReal ?_
    change _ / ((2:ℝ)^v)^3 ≤ _
    rw [div_le_iff₀ (by positivity)]
    refine (Nat.cast_le.mpr (Finset.card_filter_le ..)).trans_eq ?_
    rw [← points_card,lifted_points hf]
    exact Adaptive.frame_count S.o v
  have h₁ := hb S v h hpr hw σ
  rw [List.map_append] at h₁
  have h₂ := ha S v i h hpr hv hrec hi hin σ
  have h₀ : final S.graph σ [] (Adaptive.onPanel S v) (fun r => tally L S.q r * N.size (rough S v i ρ r)) S.q ≤
      ENNReal.ofReal x * final S.graph σ [] (Adaptive.onPanel S v) (tally (L ++ L) S.q) S.q +
        ENNReal.ofReal (x⁻¹*32^3) * final S.graph σ [] (Adaptive.onPanel S v)
          (fun r => N.size (rough S v i ρ r)) S.q := by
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
  rw [← hxx]
  change x*(B*_) + x⁻¹*32^3*(A*(x*x)*_) = (B+32^3*A)*x*_
  field_simp

/-- The mean relative volume of the rough sites after a prefix. -/
theorem rough_prefix (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p) (hp' : p < 3) (hM : 16 ≤ M)
    (hρ : ρ < 16) (hC : 0 ≤ C) : ∃ c : ℝ, 0 < c ∧ ∀ l, Windows l ρ → ∃ K : ℝ, 0 < K ∧
      ∀ (S : Arrival) (v i : ℕ) (h : S.Ready M v), Pristine ν S.q (S.panel v) → 3 ≤ v →
        IsRecord (dyadicLog (boxSum ν)) (5/6) v → width ν p v ≤ C * Qualification.amplitude ν (2^v) →
          12*2^i ≤ 2^v → 2*(2:ℝ)^i < (16-ρ)*2^v → ∀ σ : ↥S.box → ℝ≥0∞,
            mass S.graph σ (l.map (medium hν v S h.intact.nonneg).mark : List (↥S.box → ℝ≥0∞))
              (fun u r => (medium hν v S h.intact.nonneg).size (rough S v i ρ r) *
                leg S.graph (Adaptive.onPanel S v) u r) S.q ≤
              ∑ a, σ a * ENNReal.ofReal (K * ((2:ℝ)^i/2^v)^c * ∑ b ∈ S.panel v, response S.graph S.q a b) := by
  obtain ⟨c,hc,hk⟩ := rough_tally (ρ := ρ) hν hp hp' hM hρ hC
  refine ⟨c,hc,fun l hl => ?_⟩
  obtain ⟨K,hK,hh⟩ := hk l hl
  refine ⟨K,hK,fun S v i h hpr hv hrec hw hi hin σ => ?_⟩
  let N := medium hν v S h.intact.nonneg
  refine (mass_final S.graph h.intact.nonneg fun r s _ hs _ => size_mono N (rough_mono hs)).trans ?_
  exact (final_order S.graph h.intact.nonneg _ (size_measurable N (rough_seen S v i ρ))).trans
    (hh S v i h hpr hv hrec hw hi hin σ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm
end