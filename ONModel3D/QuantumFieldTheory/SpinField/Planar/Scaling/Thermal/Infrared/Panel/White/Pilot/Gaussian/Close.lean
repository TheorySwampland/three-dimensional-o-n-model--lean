module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Pilot.Gaussian.Final
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.History.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Collision
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Average the terminal prediction over the actual locations and private
exit records. The same strip admits a single bounded query for that
average, with the probabilities of the two failure events charged once. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Pilot.Gaussian

open MeasureTheory StatisticalMechanics PhaseDiagram Filter
open Equator.Window Equator.Window.Ramp
open Equator.Window.Ramp.Budget.Plan.Scale (epsilon)
open Equator.Window.Ramp.Budget.Geometry (core)
open Stress.Fixed.Construction.Displacement
open Stress.Fixed.Gap.Report (Test)
open Report.White.Predict (Coord)
open NonGaussian (boxSum)
open Screen (output)
open scoped Real

local notation "Ω" => SpinConfiguration 2

theorem close (ht : Current.BoundedTwist) {α : ℝ} (ha : 0 < α) {J : ℕ} (hJ : 0 < J)
    (p : ℕ) (hp : 20 ≤ p) :
    ∀ᶠ N : ℝ in atTop, ∀ {b : Length.Band} {R : ℕ}
      (t : Power.Grid (XY.freeState b) R N), t.α = α → t.J = J → (R:ℝ)*m b ≤ 1 → t.Bounded →
      ∀ (g : Gap 0 R ∅), 1 / g.width ≤ N^t.β →
      ∀ (P : Finset Site), Disjoint P g.band → ∀ (f : Ω → ℝ), Test f 1 → DependsOn f (P : Set Site) →
      let ν := XY.freeState b
      let X := boxSum ν R
      let W := Belt.table (N^p) g.band
      ∃ Q : Report.Gaussian.Table (Coord W) → ℝ, Test Q 1 ∧
        (∫ ω, ∫ z, t.benefitOf f ω t.f ∅ z ∂t.exits (t.U g ∅) ∂(t.law (t.U g ∅)).toMeasure) ≤
          2*(∫ σ, f σ * output X W Q σ ∂ν.toMeasure) + N⁻¹ +
            (117649*(t.J:ℝ)+343)*N^(-epsilon t.α) := by
  classical
  filter_upwards [terminal ht ha hJ p hp] with N hN
  intro b R t htα htJ hm hB g hg P hP f hf hF ν X W
  let U := t.U g ∅
  let μExit := t.exits U
  let unsafeAt (ω : t.Ω U) := (t.safe ω (t.f-1))ᶜ
  let remaining (ω : t.Ω U) := {z : t.Stops U | (t.active ω t.f z).Nonempty}
  let value (ω : t.Ω U) (z : t.Stops U) := t.benefitOf f ω t.f ∅ z
  let net (a : t.Ω U × t.Stops U) :=
    value a.1 a.2 - (unsafeAt a.1).indicator 1 a.2 - (remaining a.1).indicator 1 a.2
  let _ : Nonempty (t.Ω U) := nonempty_of_isProbabilityMeasure (t.law U).toMeasure
  let _ : Nonempty (t.Stops U) := nonempty_of_isProbabilityMeasure (t.exits U)
  obtain ⟨a,_,hmax⟩ := Finset.exists_max_image Finset.univ net Finset.univ_nonempty
  have hb (ω : t.Ω U) (z : t.Stops U) : value ω z ≤ 1 :=
    (t.benefit_bounds hB hf (t.exactAt ω t.f ∅ z) (t.issued ω t.f ∅ z)).2
  have hind (S : Set (t.Stops U)) (z : t.Stops U) : 0 ≤ S.indicator (1 : t.Stops U → ℝ) z := by
    by_cases h : z ∈ S <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, h]
  have hquery : ∃ Q : Report.Gaussian.Table (Coord W) → ℝ, Test Q 1 ∧
      net a ≤ 2*(∫ σ, f σ * output X W Q σ ∂ν.toMeasure) + N⁻¹ := by
    by_cases hs : a.2 ∈ t.safe a.1 (t.f-1) ∧ ¬(t.active a.1 t.f a.2).Nonempty
    · obtain ⟨Q,hQ,hQ'⟩ := hN t htα htJ hm hB g hg a.1 a.2 hs.1 P hP f hf hF
      refine ⟨Q,hQ,?_⟩
      calc
        net a = value a.1 a.2 := by
          simp [net, unsafeAt, remaining, hs.1, hs.2]
        _ = t.benefitAt f ∅ (t.prior a.1 a.2 t.f) := t.benefit_final a.1 f hs.2
        _ ≤ _ := hQ'
    · have hz : net a ≤ 0 := by
        change value a.1 a.2 - (unsafeAt a.1).indicator 1 a.2 -
          (remaining a.1).indicator 1 a.2 ≤ 0
        by_cases he : a.2 ∈ t.safe a.1 (t.f-1)
        · have hr : a.2 ∈ remaining a.1 := by
            by_contra hn
            exact hs ⟨he,hn⟩
          rw [Set.indicator_of_mem hr, Pi.one_apply]
          linarith only [hb a.1 a.2, hind (unsafeAt a.1) a.2]
        · have hbad : a.2 ∈ unsafeAt a.1 := he
          rw [Set.indicator_of_mem hbad, Pi.one_apply]
          linarith only [hb a.1 a.2, hind (remaining a.1) a.2]
      refine ⟨0,⟨measurable_zero,fun _ => by simp⟩,?_⟩
      simpa [output, Report.Gaussian.smooth] using hz.trans (inv_nonneg.mpr t.size.base.le)
  obtain ⟨Q,hQ,hq⟩ := hquery
  refine ⟨Q,hQ,?_⟩
  let c := 2*(∫ σ, f σ * output X W Q σ ∂ν.toMeasure) + N⁻¹
  have hpt (ω : t.Ω U) (z : t.Stops U) :
      value ω z ≤ c + (unsafeAt ω).indicator 1 z + (remaining ω).indicator 1 z := by
    have h := (hmax (ω,z) (Finset.mem_univ _)).trans hq
    change value ω z - (unsafeAt ω).indicator 1 z - (remaining ω).indicator 1 z ≤ c at h
    linarith only [h]
  have hcore : U ⊆ move 0 (box (2*R)) := by
    change core g ∅ t.w ⊆ _
    have hball : ball 0 R 2 = move 0 (box (2*R)) := by
      unfold ball
      rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, ← Nat.cast_mul, Nat.floor_natCast]
    rw [← hball]
    exact ((Finset.filter_subset _ _).trans Finset.sdiff_subset).trans
      (ball_mono ((sub_le_self _ (div_nonneg g.width_pos.le (by norm_num))).trans g.two))
  have hi : t.f-1 < t.f := by have := t.stop.positive; omega
  have hrow (ω : t.Ω U) : (∫ z, value ω z ∂μExit) ≤ c + (117649*(t.J:ℝ)+343)*N^(-epsilon t.α) := by
    calc
      _ ≤ ∫ z, c + (unsafeAt ω).indicator 1 z + (remaining ω).indicator 1 z ∂μExit :=
        integral_mono Integrable.of_finite Integrable.of_finite (hpt ω)
      _ = c + μExit.real (unsafeAt ω) + μExit.real (remaining ω) := by
        rw [integral_add Integrable.of_finite Integrable.of_finite,
          integral_add (integrable_const _) Integrable.of_finite,
          integral_const, probReal_univ, one_smul,
          integral_indicator_one (Set.to_countable (unsafeAt ω)).measurableSet,
          integral_indicator_one (Set.to_countable (remaining ω)).measurableSet]
      _ ≤ c + (117649*(t.J:ℝ)*N^(-epsilon t.α)) + 343*N^(-epsilon t.α) :=
        add_le_add (add_le_add le_rfl (t.unsafe_bound ω hcore hi)) (t.terminal_bound ω hcore)
      _ = _ := by ring
  exact (integral_mono Integrable.of_finite (integrable_const _) hrow).trans_eq (by simp [c])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Pilot.Gaussian
