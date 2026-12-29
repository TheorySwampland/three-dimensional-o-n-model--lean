module

public import ONModel3D.QuantumFieldTheory.Infrastructure.Foundation.Euclidean
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The three-dimensional scale-gap integral uses Euclidean volume.
A label contributes its ball once the integrating radius reaches its scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Volume

open Filter MeasureTheory Metric Set QFTInfra.Foundation
open scoped ENNReal Topology

abbrev Space := EuclideanSpace ℝ (Fin 3)

def center (z : Point 2) : Space := WithLp.toLp 2 z

theorem measurable_center : Measurable center :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurable

variable {ι : Type*}

/-- The union is taken in the Euclidean metric. -/
def balls (z : ι → Point 2) (s : ι → ℝ) (u : ℝ) : Set Space :=
  ⋃ i, {x | s i ≤ u ∧ x ∈ ball (center (z i)) u}

theorem ball_subset (z : ι → Point 2) (s : ι → ℝ) {u : ℝ} (i : ι) (hi : s i ≤ u) :
    ball (center (z i)) u ⊆ balls z s u :=
  fun _ hx => mem_iUnion.mpr ⟨i,hi,hx⟩

theorem balls_mono (z : ι → Point 2) (s : ι → ℝ) : Monotone (balls z s) := by
  intro u v huv x hx
  obtain ⟨i,hi,hx⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨i,hi.trans huv,ball_subset_ball huv hx⟩

theorem balls_eq_empty (z : ι → Point 2) (s : ι → ℝ) {u : ℝ} (hu : ∀ i, u < s i) :
    balls z s u = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨i,hi,_⟩ := mem_iUnion.mp hx
  exact (not_le_of_gt (hu i)) hi

def mass (z : ι → Point 2) (s : ι → ℝ) (u : ℝ) : ℝ := volume.real (balls z s u)

def density (z : ι → Point 2) (s : ι → ℝ) (u : ℝ) : ℝ := mass z s u / u^4

/-- The scale-gap integral from zero to the diameter parameter. -/
def omega (z : ι → Point 2) (s : ι → ℝ) (D : ℝ) : ℝ :=
  ∫ u in Ioc 0 D, density z s u

theorem density_nonneg (z : ι → Point 2) (s : ι → ℝ) (u : ℝ) :
    0 ≤ density z s u := div_nonneg measureReal_nonneg (by positivity)

theorem nonneg (z : ι → Point 2) (s : ι → ℝ) (D : ℝ) :
    0 ≤ omega z s D := integral_nonneg (density_nonneg z s)

theorem omega_empty [IsEmpty ι] (z : ι → Point 2) (s : ι → ℝ) (D : ℝ) :
    omega z s D = 0 := by
  simp [omega,density,mass,balls]

theorem omega_zero (z : ι → Point 2) (s : ι → ℝ) : omega z s 0 = 0 := by simp [omega]

variable [Fintype ι]

section Measurable

variable {A : Type*} [MeasurableSpace A]

theorem measurable_mass {z : A → ι → Point 2} {s : A → ι → ℝ} {u : A → ℝ}
    (hz : Measurable z) (hs : Measurable s) (hu : Measurable u) :
    Measurable (fun a => mass (z a) (s a) (u a)) := by
  let U : Set (A × Space) :=
    ⋃ i, {p | s p.1 i ≤ u p.1 ∧ dist p.2 (center (z p.1 i)) < u p.1}
  have hU : MeasurableSet U := by
    refine MeasurableSet.iUnion fun i => ?_
    exact (measurableSet_le ((measurable_pi_apply i).comp (hs.comp measurable_fst))
      (hu.comp measurable_fst)).inter
      (measurableSet_lt (measurable_snd.dist (measurable_center.comp
        ((measurable_pi_apply i).comp (hz.comp measurable_fst)))) (hu.comp measurable_fst))
  have he (a : A) : Prod.mk a ⁻¹' U = balls (z a) (s a) (u a) := by
    ext x
    simp only [U,balls,mem_preimage,mem_iUnion,mem_ofPred_eq,mem_ball]
  simpa only [he,mass,measureReal_def] using
    (measurable_measure_prodMk_left (ν := (volume : Measure Space)) hU).ennreal_toReal

/-- Joint measurability follows by taking measurable sections twice. -/
theorem measurable {z : A → ι → Point 2} {s : A → ι → ℝ} {D : A → ℝ}
    (hz : Measurable z) (hs : Measurable s) (hD : Measurable D) :
    Measurable (fun a => omega (z a) (s a) (D a)) := by
  let U : Set (A × ℝ) := {p | p.2 ∈ Ioc 0 (D p.1)}
  have hU : MeasurableSet U := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd (hD.comp measurable_fst))
  let f (p : A × ℝ) := density (z p.1) (s p.1) p.2
  have hf : Measurable f :=
    (measurable_mass (hz.comp measurable_fst) (hs.comp measurable_fst) measurable_snd).div
      (measurable_snd.pow_const 4)
  have hi : Measurable (fun a => ∫ u, U.indicator f (a,u)) :=
    (hf.indicator hU).stronglyMeasurable.integral_prod_right'.measurable
  convert hi using 1
  funext a
  rw [omega,← integral_indicator measurableSet_Ioc]
  rfl

end Measurable

theorem mass_finite (z : ι → Point 2) (s : ι → ℝ) (u : ℝ) :
    volume (balls z s u) < ⊤ := by
  have hs : balls z s u ⊆ ⋃ i, ball (center (z i)) u := by
    intro x hx
    obtain ⟨i,_,hx⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i,hx⟩
  refine (measure_mono hs).trans_lt ((measure_iUnion_le _).trans_lt ?_)
  rw [tsum_fintype]
  exact ENNReal.sum_lt_top.mpr fun _ _ => measure_ball_lt_top

theorem mass_mono (z : ι → Point 2) (s : ι → ℝ) : Monotone (mass z s) :=
  fun _ v huv => measureReal_mono (balls_mono z s huv) (mass_finite z s v).ne

theorem integrable (z : ι → Point 2) (s : ι → ℝ) (D : ℝ) (hs : ∀ i, 0 < s i) :
    IntegrableOn (density z s) (Ioc 0 D) := by
  classical
  let S := insert (1:ℝ) (Finset.univ.image s)
  have hS : S.Nonempty := ⟨1,Finset.mem_insert_self ..⟩
  let a := S.min' hS
  have ha : 0 < a := by
    rcases Finset.mem_insert.mp (Finset.min'_mem S hS) with h | h
    · rw [show a = 1 from h]
      exact zero_lt_one
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
    rw [show a = s i from hi.symm]
    exact hs i
  have hmin (i : ι) : a ≤ s i := Finset.min'_le S _
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hm : Measurable (density z s) :=
    (measurable_mass (z := fun _ : ℝ => z) (s := fun _ => s)
      measurable_const measurable_const measurable_id).div (measurable_id.pow_const 4)
  refine Measure.integrableOn_of_bounded (M := mass z s D / a^4) measure_Ioc_lt_top.ne
    hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  rw [Real.norm_of_nonneg (density_nonneg z s u)]
  by_cases hu' : u < a
  · rw [density,mass,balls_eq_empty z s (fun i => hu'.trans_le (hmin i)),measureReal_empty,zero_div]
    exact div_nonneg measureReal_nonneg (pow_nonneg ha.le _)
  exact (div_le_div_of_nonneg_right (mass_mono z s hu.2) (pow_nonneg hu.1.le _)).trans
    (div_le_div_of_nonneg_left measureReal_nonneg (pow_pos ha _) (pow_le_pow_left₀ ha.le (le_of_not_gt hu') _))

/-- Lebesgue volume of the Euclidean unit ball. -/
def unitVolume : ℝ := volume.real (ball (0 : Space) 1)

theorem unitVolume_pos : 0 < unitVolume :=
  ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne

theorem ball_volume (x : Space) {u : ℝ} (hu : 0 < u) :
    volume.real (ball x u) = u ^ 3 * unitVolume := by
  rw [measureReal_def,Measure.addHaar_ball_of_pos _ _ hu,finrank_euclideanSpace_fin,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hu.le _)]
  rfl

/-- Each label contributes a logarithmic lower bound. -/
theorem log_le (z : ι → Point 2) (s : ι → ℝ) (D : ℝ)
    (hs : ∀ i, 0 < s i) (i : ι) (hi : s i ≤ D) :
    unitVolume * Real.log (D / s i) ≤ omega z s D := by
  have hcont : ContinuousOn (fun u : ℝ => u⁻¹) (Icc (s i) D) :=
    continuousOn_id.inv₀ fun _ hu => ((hs i).trans_le hu.1).ne'
  have hInv : IntegrableOn (fun u : ℝ => u⁻¹) (Ioc (s i) D) :=
    hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hd := integrable z s D hs
  have hsub : Ioc (s i) D ⊆ Ioc 0 D := fun _ hu => ⟨(hs i).trans hu.1,hu.2⟩
  calc
    _ = ∫ u in Ioc (s i) D, unitVolume * u⁻¹ := by
      rw [integral_const_mul,← intervalIntegral.integral_of_le hi,
        integral_inv_of_pos (hs i) ((hs i).trans_le hi)]
    _ ≤ ∫ u in Ioc (s i) D, density z s u := by
      refine setIntegral_mono_on (hInv.const_mul _) (hd.mono_set hsub) measurableSet_Ioc fun u hu => ?_
      have hu₀ := (hs i).trans hu.1
      have hb := measureReal_mono (ball_subset z s i hu.1.le) (mass_finite z s u).ne
      rw [ball_volume _ hu₀] at hb
      calc
        _ = (u^3 * unitVolume) / u^4 := by field_simp
        _ ≤ _ := div_le_div_of_nonneg_right hb (pow_nonneg hu₀.le _)
    _ ≤ _ := setIntegral_mono_set hd (.of_forall (density_nonneg z s)) hsub.eventuallySubset

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Volume
end
