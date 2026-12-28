module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Dual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Projection
import ONModel3D.StatisticalMechanics.GibbsLimit

/-! Compare two distant readings at the same lattice and point
width. The supremum over the wall may be taken before either
limit, and the interior is then resampled exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior

open Filter MeasureTheory StatisticalMechanics
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Source (density)
open Wall (vacuum)
open scoped Topology

variable {ι κ : Type*} {l : Filter ι} {m : Filter κ} {N : ι → ℕ}
  {V : ℝ → κ → ι → Wall.Observable} {d C L s : ℝ}
open Stress.Fixed (gibbsAverage integral_gibbsAverage_mul)
open NonGaussian.Threshold (free_at_chi)
variable {y y' ε : ℝ}

def Compare (l : Filter ι) (m : Filter κ) (N : ι → ℕ)
    (V : ℝ → κ → ι → Wall.Observable) (d : ℝ) : Prop :=
  ∀ s > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ y : ℝ in atTop, ∀ᶠ y' : ℝ in atTop,
    ∀ᶠ z in m.curry l, ∀ F : Observable, IsBoundedObservable F →
      DependsOn F (box ⌊s * N z.2⌋₊ : Set Site) → prediction F ⌊s * N z.2⌋₊ ≤ 1 →
      |evaluate V d y z.1 z.2 F - evaluate V d y' z.1 z.2 F| ≤ ε

theorem uniform_difference [m.NeBot] (hε : 0 < ε)
    (hu : Stable l m N V d s y) (hv : Stable l m N V d s y')
    (h : ∀ X : ι → Observable, (∀ᶠ j in l, UnitWall ⌊s * N j⌋₊ (X j)) →
      ∀ᶠ z in m.curry l,
        |evaluate V d y z.1 z.2 (X z.2) - evaluate V d y' z.1 z.2 (X z.2)| ≤ ε/2) :
    ∀ᶠ z in m.curry l, ∀ F : Observable, UnitWall ⌊s * N z.2⌋₊ F →
      |evaluate V d y z.1 z.2 F - evaluate V d y' z.1 z.2 F| ≤ ε := by
  classical
  refine eventually_curry_iff.mpr ?_
  filter_upwards [hu (ε/4) (by positivity),hv (ε/4) (by positivity)] with a ha ha'
  let Bad (j : ι) (F : Observable) := UnitWall ⌊s * N j⌋₊ F ∧
    ¬ |evaluate V d y a j F - evaluate V d y' a j F| ≤ ε
  let X (j : ι) := if hj : ∃ F, Bad j F then hj.choose else 0
  have hx (j) : UnitWall ⌊s * N j⌋₊ (X j) := by
    unfold X
    split
    · rename_i hj
      exact hj.choose_spec.1
    · exact UnitWall.zero _
  obtain ⟨b,hb,hb',hc⟩ :=
    (ha.and (ha'.and (eventually_curry_iff.mp (h X (.of_forall hx))))).exists
  filter_upwards [hb,hb',hc] with j hj hj' he
  intro F hF
  by_contra hn
  have hh : ∃ G, Bad j G := ⟨F,hF,hn⟩
  have hbad : Bad j (X j) := by
    rw [show X j = hh.choose from dite_eq_left hh]
    exact hh.choose_spec
  apply hbad.2
  have h₁ := hj _ (hx j)
  have h₂ := hj' _ (hx j)
  change |evaluate V d y b j (X j) - evaluate V d y' b j (X j)| ≤ ε / 2 at he
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp h₁, abs_le.mp h₂, abs_le.mp he]

private theorem project_evaluate {z : κ × ι} {F : Observable} (hs : 0 < s)
    (hn : 0 < N z.2) (hy : 2*s < y) (hf : IsBoundedObservable F)
    (hv : DependsOn (V y z.1 z.2) {x : Site | y/2 * N z.2 ≤ ‖x‖}) (d : ℝ) :
    evaluate V d y z.1 z.2 (gibbsAverage (box (⌊s * N z.2⌋₊ - 1)) F) =
      evaluate V d y z.1 z.2 F := by
  have hp : (0 : ℝ) < N z.2 := by positivity
  unfold evaluate
  apply congrArg (y ^ (2*d) * ·)
  refine integral_gibbsAverage_mul (Λ := box (⌊s * N z.2⌋₊ - 1)) (free_isGibbs free_at_chi) hf
    (.of_continuous (V y z.1 z.2).continuous) (fun σ η => hv ?_)
  intro x hx
  change y / 2 * N z.2 ≤ ‖x‖ at hx
  have hu : x ∉ box (⌊s * N z.2⌋₊ - 1) := by
    intro he
    have ha := Critical.mem_box_norm.mp (Critical.Cut.box_subset
      (Nat.sub_le ⌊s * N z.2⌋₊ 1) he)
    have hb := ha.trans (Nat.floor_le (mul_nonneg hs.le hp.le))
    exact ((mul_lt_mul_of_pos_right (show s < y / 2 by linarith) hp).trans_le hx).not_ge hb
  simp [fillRegion,hu]

theorem Compare.of_rate [m.NeBot] (hn : Tendsto N l atTop)
    (hv : ∀ y : ℝ, 0 < y → ∀ᶠ z in m.curry l,
      DependsOn (V y z.1 z.2) {x : Site | y / 2 * N z.2 ≤ ‖x‖})
    (hw : ∀ s : ℝ, 0 < s → ∀ᶠ y in atTop, Stable l m N V d s y)
    (h : ∀ s : ℝ, 0 < s → ∃ B L : ℝ, ∀ X : ι → Observable,
      (∀ᶠ j in l, UnitWall ⌊s * N j⌋₊ (X j)) →
      ∃ (G : ℝ → ℝ) (b : ℝ), ∀ y : ℝ, L < y →
        Tendsto (fun z => y ^ (2*d) * pairing X V y z) (m.curry l) (𝓝 (G y)) ∧
        |G y - b| ≤ B * y⁻¹) :
    Compare l m N V d := by
  intro s hs ε hε
  obtain ⟨B,L,hb⟩ := h s hs
  have ht : Tendsto (fun y : ℝ => B * y⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul B
  have hu := ht.eventually_lt_const (by positivity : 0 < ε/4)
  filter_upwards [eventually_gt_atTop (2*s),eventually_gt_atTop L,hu,hw s hs]
    with y hy hy' he hh
  filter_upwards [eventually_gt_atTop (2*s),eventually_gt_atTop L,hu,hw s hs]
    with t ht ht' he' hh'
  have h₀ : ∀ᶠ z in m.curry l, ∀ F : Observable, UnitWall ⌊s * N z.2⌋₊ F →
      |evaluate V d y z.1 z.2 F - evaluate V d t z.1 z.2 F| ≤ ε := by
    apply uniform_difference hε hh hh'
    intro X hx
    obtain ⟨G,b,hG⟩ := hb X hx
    obtain ⟨hY,hY'⟩ := hG y hy'
    obtain ⟨hT,hT'⟩ := hG t ht'
    have hu' : |G y - G t| < ε/2 := by
      refine (abs_sub_le _ b _).trans_lt ?_
      rw [abs_sub_comm b]
      linarith only [hY'.trans_lt he,hT'.trans_lt he']
    exact (hY.sub hT).abs.eventually_le_const hu'
  have hN : ∀ᶠ z in m.curry l, 0 < N z.2 ∧ 0 < ⌊s * N z.2⌋₊ :=
    eventually_curry_iff.mpr (.of_forall fun _ => (hn.eventually (eventually_gt_atTop 0)).and
      (((tendsto_nat_floor_mul_atTop _ hs).comp hn).eventually (eventually_gt_atTop 0)))
  filter_upwards [h₀,hN,hv y (by linarith),hv t (by linarith)] with z hz hn' hY hT
  intro F hf hl hp
  have hd := hz _ (project_unit hn'.2 hf hl hp)
  rwa [project_evaluate (z := z) hs hn'.1 hy hf hY d,
    project_evaluate (z := z) hs hn'.1 ht hf hT d] at hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior
end
