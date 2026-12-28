module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing.Weighted
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Four.Free
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh.Boundary

/-! Uniform separated moment bounds in an arbitrary heated row.
Insert the magnetic unit in the individual coefficients of the
same-color pairing inequality before taking any limits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Component

open Critical Collision Filter MeasureTheory NonGaussian Pairing Harmonic
open StatisticalMechanics.PhaseDiagram

variable {ι : Type} [Fintype ι] {ν : State} {z : UnitFn}

/-- A real magnetic product. The multiplier is included on every leg. -/
def test (t : ℝ) (l : ι → Fin 2) (x : ι → Site) (σ : SpinConfiguration 2) : ℝ :=
  ∏ i, t * (σ (x i)).val (l i)

def reading (ν : State) (t : ℝ) (l : ι → Fin 2) (x : ι → Site) : ℝ :=
  ∫ σ, test t l x σ ∂ν.toMeasure

theorem reading_eq (ν : State) (t : ℝ) {n : ℕ} (l : Fin n → Fin 2) (x : Fin n → Site) :
    reading ν t l x = t^n * spinMoment ν l x := by
  simp only [reading, test, spinMoment, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, integral_const_mul]

omit [Fintype ι] in
private theorem wick_le [LinearOrder ι] {C : ι → ι → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hC : ∀ i j, 0 ≤ C i j) (h : ∀ i j, i ≠ j → C i j ≤ B) (s : Finset ι) :
    pairSum C s ≤ pairSum (fun _ _ => B) s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    have hi := s.min'_mem hs
    rw [pairSum_step _ hi s.min'_le, pairSum_step (fun _ _ => B) hi s.min'_le]
    exact Finset.sum_le_sum fun j hj => mul_le_mul
      (h _ j (Finset.mem_erase.mp hj).1.symm) (ih _ (erase_pair_ssubset hi j))
      (pairSum_nonneg hC _) hB

/-- Unequal multipliers attached to the individual legs. This form
can charge a singularity to both endpoints of the Wick pair. -/
theorem weighted_le [LinearOrder ι] {b C : ℝ} (hb : b ∈ Set.Ioc 0 betaChi)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hC : 0 ≤ C) (l : ι → Fin 2) (x : ι → Site)
    (h : ∀ i j, i ≠ j → w i * w j * spinTwoPoint (XY.freeState b) (x j - x i) ≤ C) :
    (∫ σ, ∏ i, w i * (σ (x i)).val (l i) ∂(XY.freeState b).toMeasure) ≤
      pairSum (fun _ _ : ι => C) Finset.univ := by
  have hi := Mesh.planar_input hb.1 (hb.2.trans NonGaussian.Threshold.betaChi_le_critical)
  let T := Finset.univ.image x
  let c (i : ι) (y : Site) := if y = x i then w i else (0 : ℝ)
  have hc (i) (y) (_ : y ∈ T) : 0 ≤ c i y := by unfold c; split; exact hw i; exact le_rfl
  have he (i : ι) (σ : SpinConfiguration 2) (j : Fin (2 : ℕ+)) :
      weightedSpin T (c i) σ j = w i * (σ (x i)).val j := by
    have hx : x i ∈ T := Finset.mem_image_of_mem x (Finset.mem_univ i)
    simp [weightedSpin_apply, c, ite_mul, hx]
  let D := sameColor l (weightedPair (XY.freeState b) T c)
  have hn (i j : ι) : 0 ≤ D i j := by
    unfold D sameColor
    split
    · exact weightedPair_nonneg hi.positive hc _ _
    exact le_rfl
  have hd (i j : ι) (hij : i ≠ j) : D i j ≤ C := by
    unfold D sameColor
    split
    · simp only [weightedPair, he, mul_mul_mul_comm (w i) _ (w j) _, integral_const_mul,
        hi.symmetric.coordinate_pair hi.reflected.stationary]
      norm_num
      nlinarith only [h i j hij, hC]
    exact hC
  have hw := weighted_le_sameColor hi.symmetric hi.positive (Bridge.freeState_opposite hb.1.le)
    hc l Finset.univ
  refine le_trans (le_of_eq ?_) (hw.trans (wick_le hC hn hd _))
  exact integral_congr_ae (Eventually.of_forall fun σ =>
    Finset.prod_congr rfl fun i _ => (he i σ (l i)).symm)

/-- A separated point estimate from the pairing inequality with finitely
supported single-site coefficients. -/
theorem reading_le [LinearOrder ι] {b t C : ℝ} (hb : b ∈ Set.Ioc 0 betaChi)
    (ht : 0 ≤ t) (hC : 0 ≤ C) (l : ι → Fin 2) (x : ι → Site)
    (h : ∀ i j, i ≠ j → t^2 * spinTwoPoint (XY.freeState b) (x j - x i) ≤ C) :
    reading (XY.freeState b) t l x ≤ pairSum (fun _ _ : ι => C) Finset.univ := by
  exact weighted_le hb (fun _ => t) (fun _ => ht) hC l x
    (fun i j hij => by simpa only [sq] using h i j hij)

/-- The critical two-point upper bound pays for every temperature in
the band. The cardinality is fixed, while the component colors and the
placement of the sites may vary freely. -/
theorem separated (ι : Type) [Fintype ι] (hz : SeparatedBound ν z) {t : ℝ} (ht : 0 < t) :
    ∃ B > (0 : ℝ), ∀ᶠ k : ℕ in atTop, ∀ b ∈ Set.Ioc 0 betaChi,
      ∀ (l : ι → Fin 2) (x : ι → Site), Scale.Gap x (t * 2^k) →
      reading (XY.freeState b) (z (Magnetic.mesh k)).val l x ≤ B := by
  let _ : LinearOrder ι := LinearOrder.lift' _ (Fintype.equivFin ι).injective
  obtain ⟨C, hc, hb⟩ := hz.apart t ht
  have hm : Tendsto Magnetic.mesh atTop atBot :=
    Ratio.tendsto_atBot_of_vanishing (Magnetic.vanishing tendsto_id)
  let D := pairSum (fun _ _ : ι => C) Finset.univ
  refine ⟨|D| + 1, by positivity, ?_⟩
  filter_upwards [hm.eventually hb] with k hk b hβ l x hx
  refine le_trans (reading_le hβ (z _).property.le hc.le l x ?_)
    ((le_abs_self D).trans (le_add_of_nonneg_right zero_le_one))
  intro i j hij
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) (hk (x j - x i) ?_)
  · rw [StatisticalMechanics.free_unique hz.free NonGaussian.Threshold.free_at_chi]
    exact Threshold.free_twoPoint_mono hβ.1.le hβ.2 _
  change t ≤ ((2:ℝ)^k)⁻¹ * (‖x j - x i‖ + 1)
  rw [← div_eq_inv_mul, le_div_iff₀ (by positivity), ← dist_eq_norm]
  exact (hx j i hij.symm).trans (le_add_of_nonneg_right zero_le_one)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Component
