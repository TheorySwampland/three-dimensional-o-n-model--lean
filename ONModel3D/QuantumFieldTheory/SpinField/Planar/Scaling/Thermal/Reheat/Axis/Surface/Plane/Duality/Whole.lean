module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Duality.Heat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Crossing.Whole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Duality.Whole
import Mathlib.Tactic.Linarith

/-! Carry the sparse interpolation estimate for thermal rows to
the ultralimit and infer real-time commutation. -/


@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Duality

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane (Bit data)
open Equator.Plane.Bridge (Config Row)
open UniqueCFT.Entropy
open Length (Band)
open scoped Topology InnerProductSpace


open Ultra
open Light.Plane (Framed nested nested_le)
open Lower.Crossing (Passage rawPlus rawMinus R R₀)
open Speed.Crossing (wholeSample latticeSample latticeClock)
open Lower.Duality (SparseRow passage_of_budget)

variable (χ : ℕ → Band) {t : ℕ → ℝ}
  {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
  (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
  (ht : Tendsto t U atTop)

include hW ht in
private theorem row_passage {β : ℝ}
    (hPass : ∀ {ι : Type} {V : Filter ι} {r : ι → ℝ}, Tendsto r V atTop →
      ∀ {s u h B : ℝ}, 0 < h → h ≤ s → |u| < h/8 → 1 ≤ B → ∀ {F G J : ι → ℂ → ℂ},
        (∀ᶠ i in V, DifferentiableOn ℂ (F i) (Lower.Crossing.box (-h) h h) ∧
          ∀ z ∈ Lower.Crossing.box (-h) h h, ‖F i z‖ ≤ Real.exp (β*h*r i)) →
        (∀ᶠ i in V, DifferentiableOn ℂ (G i) (Lower.Crossing.box 0 h h) ∧
          ∀ z ∈ Lower.Crossing.box 0 h h, ‖G i z‖ ≤ B) →
        (∀ᶠ i in V, DifferentiableOn ℂ (J i) (Lower.Crossing.box 0 h h) ∧
          ∀ z ∈ Lower.Crossing.box 0 h h, ‖J i z‖ ≤ B) →
        (∀ᶠ i in V, ∀ j : ℕ, 0 < j → (j : ℝ) ≤ h*r i →
          ‖F i (((j : ℝ)*(r i)⁻¹ : ℝ) : ℂ) - G i (((j : ℝ)*(r i)⁻¹ : ℝ) : ℂ)‖ ≤
            Real.exp (-h*r i)) →
        (∀ᶠ i in V, ∀ j : ℕ, 0 < j → (j : ℝ) ≤ h*r i →
          ‖F i (-(((j : ℝ)*(r i)⁻¹ : ℝ) : ℂ)) - J i (((j : ℝ)*(r i)⁻¹ : ℝ) : ℂ)‖ ≤
            Real.exp (-h*r i)) →
        Passage V s u G J)
    {s : ℕ} {h u : ℝ} (hs : 0 < s) (hh : 0 < h) (hh' : h ≤ 1/8) (hu : |u| < h/8)
    {X Y : operators Light.Wave.Layer} (hX : ∀ᶠ i in U, ∃ B, Light.Plane.rowOn W X i B)
    (ξ η : sections (family χ))
    (hrows : ∀ᶠ i in U, SparseRow (R₀ t i) h β (wholeSample χ t W X Y ξ η s i)) :
    Passage (nested U W : Filter Index) s u
      (rawPlus (latticeClock χ t) X Y (push χ ξ) (push χ η) s)
      (rawMinus (latticeClock χ t) X Y (push χ ξ) (push χ η) s) := by
  classical
  let V := nested U W
  let G := rawPlus (latticeClock χ t) X Y (push χ ξ) (push χ η) s
  let J := rawMinus (latticeClock χ t) X Y (push χ ξ) (push χ η) s
  let S := wholeSample χ t W X Y ξ η s
  let L := latticeSample χ t X Y (push χ ξ) (push χ η) s
  let F (p : Index) : ℂ → ℂ := if hp : SparseRow (R t p) h β (S p.1) then hp.choose else 0
  have hrate := Lower.Crossing.R_atTop (nested_le U hW) ht
  have hSr : ∀ᶠ p in V, SparseRow (R t p) h β (S p.1) :=
    Light.Plane.eventually_nested.mpr (hrows.mono fun _ hi =>
      .of_forall fun p => by simpa only [Lower.Crossing.R_row,S] using hi)
  have hF : ∀ᶠ p in V, DifferentiableOn ℂ (F p) (Lower.Crossing.box (-h) h h) ∧
      (∀ z ∈ Lower.Crossing.box (-h) h h, ‖F p z‖ ≤ Real.exp (β*h*R t p)) ∧
      ∀ j : ℤ, j ≠ 0 → (j.natAbs : ℝ) ≤ h*R t p →
        ‖F p ((j : ℂ)/(R t p : ℂ)) - S p.1 j‖ ≤ 2*Real.exp (-(2*h)*R t p) :=
    hSr.mono fun p hp => by simpa only [F,dite_eq_left hp] using hp.choose_spec
  have hs₁ : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hhs : h ≤ (s : ℝ) := by linarith only [hh',hs₁]
  have hclose := Speed.Crossing.sample_close (t := t) (Y := Y) χ hW hX ξ η s h 1
  have hraw := Speed.Crossing.raw_samples χ (nested_le U hW) ht X Y (push χ ξ) (push χ η) s
  have hone := Lower.Crossing.double_exp hrate (show -(2*h) < -(3*h/2) by linarith only [hh])
  have htwo := Lower.Crossing.double_exp hrate (show -(3*h/2) < -h by linarith only [hh])
  have hgrid : ∀ᶠ p in V, ∀ j : ℕ, 0 < j → (j : ℝ) ≤ h*R t p →
      let z := (((j : ℝ)*(R t p)⁻¹ : ℝ) : ℂ)
      ‖F p z - G p z‖ ≤ Real.exp (-h*R t p) ∧
      ‖F p (-z) - J p z‖ ≤ Real.exp (-h*R t p) := by
    filter_upwards [hF,hclose,hraw,hone,htwo] with p hp hc hr h₁ h₂ j hj hjr
    let z := (((j : ℝ)*(R t p)⁻¹ : ℝ) : ℂ)
    have hz : (j : ℂ)/(R t p : ℂ) = z := by
      simp only [z,div_eq_mul_inv,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast]
    have hR := (Lower.Crossing.R_pos t p).le
    have hcr := hc j hj hjr
    have harr := hr j hj (hjr.trans (mul_le_mul_of_nonneg_right hhs hR))
    have hpj := hp.2.2 (j : ℤ) (by exact_mod_cast hj.ne')
      (by simpa only [Int.natAbs_natCast] using hjr)
    have hmj := hp.2.2 (-(j : ℤ)) (by omega)
      (by simpa only [Int.natAbs_neg,Int.natAbs_natCast] using hjr)
    rw [Int.cast_natCast,hz] at hpj
    rw [Int.cast_neg,Int.cast_natCast,neg_div,hz] at hmj
    have he₁ : Real.exp (-1*R t p) ≤ Real.exp (-(2*h)*R t p) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [hh']) hR)
    have he₂ : Real.exp (-(1/2)*R t p) ≤ Real.exp (-(2*h)*R t p) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [hh']) hR)
    have compare {f w l g : ℂ}
        (hfw : ‖f-w‖ ≤ 2*Real.exp (-(2*h)*R t p))
        (hlw : ‖l-w‖ ≤ Real.exp (-1*R t p))
        (hgl : ‖g-l‖ ≤ Real.exp (-(1/2)*R t p)) : ‖f-g‖ ≤ Real.exp (-h*R t p) := by
      have h₃ := norm_sub_le_norm_sub_add_norm_sub f w g
      have h₄ := norm_sub_le_norm_sub_add_norm_sub w l g
      rw [norm_sub_rev w l,norm_sub_rev l g] at h₄
      linarith only [h₃,h₄,hfw,hlw.trans he₁,hgl.trans he₂,h₁,h₂]
    change ‖F p z - G p z‖ ≤ _ ∧ ‖F p (-z) - J p z‖ ≤ _
    exact ⟨compare hpj hcr.1 harr.1,compare hmj hcr.2 harr.2⟩
  obtain ⟨B,_,hb⟩ := Lower.Crossing.raw_bound (latticeClock χ t) X Y (push χ ξ) (push χ η)
  refine hPass hrate hh hhs hu (le_max_left 1 B) (hF.mono fun _ hp => ⟨hp.1,hp.2.1⟩) ?_ ?_
    (hgrid.mono fun _ hp j hj hjr => (hp j hj hjr).1)
    (hgrid.mono fun _ hp j hj hjr => (hp j hj hjr).2)
  · exact .of_forall fun p => ⟨(Lower.Crossing.rawPlus_entire _ _ _ _ _ _ p).differentiableOn,
      fun z hz => (hb s p z hz.1 (hz.2.1.trans hhs)).1.trans (le_max_right _ _)⟩
  · exact .of_forall fun p => ⟨(Lower.Crossing.rawMinus_entire _ _ _ _ _ _ p).differentiableOn,
      fun z hz => (hb s p z hz.1 (hz.2.1.trans hhs)).2.trans (le_max_right _ _)⟩

/-- Signed interpolation of genuine whole-plane rows implies real-time
commutation with an arbitrary second observation. -/
theorem commute_of_sparse_rows :
    ∃ β : ℝ, 0 < β ∧ ∀ {s : ℕ} {h u : ℝ} {P : Patch} {X Y : operators Light.Wave.Layer},
      0 < s → 0 < h → h ≤ 1/8 → |u| < h/8 → Framed (nested U W) t P →
      Light.Wave.On (nested U W) P X →
      (∀ ξ η : sections (family χ), ∀ᶠ i in U,
        SparseRow (R₀ t i) h β (wholeSample χ t W X Y ξ η s i)) →
      Commute (time χ (nested_le U hW) ht (u : ℂ) * observe χ (nested_le U hW) ht X *
        time χ (nested_le U hW) ht (-(u : ℂ))) (observe χ (nested_le U hW) ht Y) := by
  obtain ⟨β,hβ,hPass⟩ := passage_of_budget
  refine ⟨β,hβ,?_⟩
  intro s h u P X Y hs hh hh' hu hP hX hrows
  have hn : Tendsto (fun i => ⌊Real.exp (t i)⌋₊) U atTop := by
    refine tendsto_atTop.mpr fun n => ?_
    filter_upwards [(Real.tendsto_exp_atTop.comp ht).eventually_ge_atTop (n : ℝ)] with i hi
    exact (Nat.le_floor_iff (Real.exp_pos _).le).mpr hi
  refine commute_of_passage χ (nested_le U hW) ht (D := latticeClock χ t)
    (fun _ hs => Speed.Crossing.latticeClock_heat χ (nested_le U hW) ht hs)
    (show 0 < (s : ℝ) by exact_mod_cast hs) hP hX ?_
  intro x y
  obtain ⟨ξ,hξ⟩ := vector_surjective U hn (toWhole χ hW ht x)
  obtain ⟨η,hη⟩ := vector_surjective U hn (toWhole χ hW ht y)
  refine ⟨push χ ξ,push χ η,?_,?_,
    row_passage χ hW ht hPass hs hh hh' hu (hP.rowOn hW hX) ξ η (hrows ξ η)⟩
  · rw [← embed_vector χ (nested_le U hW),hξ,embed_toWhole]
  · rw [← embed_vector χ (nested_le U hW),hη,embed_toWhole]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Duality
end
