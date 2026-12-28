module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Partition
import ONModel3D.StatisticalMechanics.Stiffness.Shell.Result

/-! The annular inverse tilt reads only the middle band. Exchanging the
roles of the band and of the protected regions therefore bounds the
cost of the two end cuts by the same two collar estimates. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Restore

open Filter MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge.Twist
open FixedCenter.Four
open Stress.Fixed.Construction.WallGate NonGaussian
open NonGaussian.Threshold (betaChi_pos)
open Delete (ends observed annulus cutBox)
open Thermal.Ring (inner radius)
open Ring.Lattice (band graph graph_le retain retain_le shift)
open Ring.Endpoint (angles spin continuous_spin)
open XY.Current (internalBonds mem_internal)

variable {K R B n : ℕ} {Λ Ω : Finset Site} {b C : ℝ} {p : Wall.Pair}

/-- Every neighbour of an unobserved point is well inside the finite
retained region. This includes the two end layers of each cut. -/
theorem inside (hg : Wall.Geometry p B K n) {x y : Site}
    (hx : x ∉ ends K (radius B K n)) (hy : |‖y‖ - ‖x‖| ≤ 1) :
    y ∈ cutBox B K n := by
  apply Delete.annulus_subset hg
  obtain ⟨hl, hu⟩ := not_or.mp hx
  have hb : (1 : ℝ) ≤ B := by
    have := hg.collar
    exact_mod_cast (show 1 ≤ B by omega)
  obtain ⟨h₁, h₂⟩ := abs_le.mp hy
  have hi : (radius B K n : ℝ) < ‖x‖ := lt_of_not_ge hl
  have ho : ‖x‖ < 2 * (K : ℝ) * radius B K n := lt_of_not_ge hu
  refine Finset.mem_filter.mpr ⟨Critical.mem_box_norm.mpr ?_, ?_⟩
  · rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    linarith only [hg.fits.outside, h₂, ho, norm_nonneg x,
      le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) n) hb]
  · exact (div_le_self (mul_nonneg (Ring.inner_pos hg.collar hg.size).le
      (Nat.cast_nonneg n)) hb).trans ((Delete.inner_small hg).le.trans
        (hi.le.trans (by linarith only [h₁])))

theorem band_subset (hg : Wall.Geometry p B K n) :
    band K (radius B K n) ⊆ cutBox B K n := by
  intro x hx
  have he := Delete.disjoint (show 1 ≤ K by have := hg.size; omega)
    hg.fits.radius_pos (band K (radius B K n))
  exact inside hg (x := x)
    (fun h => Finset.disjoint_left.mp he ((Delete.mem_observed hx).mpr h) hx) (by simp)

theorem retained (hg : Wall.Geometry p B K n) (e : ↥(internalBonds Ω))
    (he : Angle.start Ω e ∈ (region Ω (observed Ω K (radius B K n)))ᶜ ∨
      Angle.stop Ω e ∈ (region Ω (observed Ω K (radius B K n)))ᶜ) :
    e.val ∈ internalBonds (cutBox B K n) := by
  have ht := Stiffness.Shell.norm_target e.val
  apply mem_internal.mpr
  rcases he with h | h
  · have hx : e.val.1 ∉ ends K (radius B K n) := fun hx =>
      Finset.mem_compl.mp h (mem_region.mpr ((Delete.mem_observed (Angle.start Ω e).property).mpr hx))
    exact ⟨inside hg hx (by simp), inside hg hx ht⟩
  · have hx : target e.val ∉ ends K (radius B K n) := fun hx =>
      Finset.mem_compl.mp h (mem_region.mpr ((Delete.mem_observed (Angle.stop Ω e).property).mpr hx))
    exact ⟨inside hg hx (by rwa [abs_sub_comm]), inside hg hx (by simp)⟩

theorem finite (Ω : Finset Site) (hg : Wall.Geometry p B K n) (hb : b ∈ Set.Icc 0 betaChi)
    {D : ℝ} (hw : Angle.UniformCross Ω (observed Ω K (radius B K n)) (band K (radius B K n)) D)
    {F : (↥Ω → Circle) → ℝ} (hf : Continuous F) (hp : ∀ z, 0 ≤ F z)
    (hd : ∀ z w, (∀ x ∈ region Ω (band K (radius B K n)), z x = w x) → F z = F w) :
    (∫ z, F z ∂(angles (graph Ω K (radius B K n) hb.1)).toMeasure) ≤
      Real.exp (2 * D) *
        ∫ z, F z ∂(angles (retain (cutBox B K n) Ω K (radius B K n) hb.1)).toMeasure := by
  let R := radius B K n
  let G := graph Ω K R hb.1
  let H := retain (cutBox B K n) Ω K R hb.1
  let T := observed Ω K R
  have hH : 0 ≤ H.coupling := H.nonneg
  have hle : H.coupling ≤ G.coupling := retain_le _ _ _ _ _
  have hs : Disjoint (band K R) T := (Delete.disjoint
    (show 1 ≤ K by have := hg.size; omega) hg.fits.radius_pos Ω).symm
  have hdis := region_disjoint (Ω := Ω) hs
  have hsep : Separates (Angle.start Ω) (Angle.stop Ω) G.coupling H.coupling
      (region Ω (band K R)) (region Ω T)ᶜ (region Ω T) := by
    refine ⟨fun _ hx => Finset.mem_compl.mpr (Finset.disjoint_left.mp hdis hx),
      disjoint_compl_left, hH, hle, fun _ _ => by simp, fun e he => ?_⟩
    exact ite_eq_left (retained hg e he)
  have hpin : PinBound (graphWeight (Angle.start Ω) (Angle.stop Ω) H.coupling)
      (region Ω (band K R)) (region Ω T) (Real.exp (2 * D)) := by
    apply Angle.pinBound_of_cross hH hdis
    intro a ha
    rw [Angle.pinField_region, Angle.pinField_region]
    exact (Angle.cross_mono (Angle.start Ω) (Angle.stop Ω) (J' := fun _ => betaChi)
      hH (hle.trans (graph_le Ω K R hb.1 hb.2))
      (Angle.supported_nonneg _ _ ha.le) (Angle.supported_nonneg _ _ ha.le)
      le_rfl le_rfl (Angle.supported_disjoint a (Finset.disjoint_left.mp hs))).trans
        (Angle.uniformCross_swap hw a ha)
  have ha := average_upper hsep (Real.exp_pos (2 * D)) hpin hf hp hd
  rw [graphWeight_eq, graphWeight_eq] at ha
  change (∫ z, F z ∂Word.law G.charge G.coupling) ≤
    Real.exp (2 * D) * ∫ z, F z ∂Word.law H.charge H.coupling
  rw [Word.integral_law, Word.integral_law]
  exact ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Restore
