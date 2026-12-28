module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Local.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Gap

/-! Control of both local readings by the damage on the panel.
The graph enters through the ordinary and marked responses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Local

open MeasureTheory Filter NonGaussian Bridge Threshold
open Long.Cone.Order (near cross gap_damage final final_mono final_scale)
open Long.Cone.State (Window place)
open Height.Wave (Space)
open Relative (duration duration_pos)
open NearLeg (width)
open Arrival
open scoped ENNReal Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {M : ℕ} {f h : Space → ℝ} {R p C : ℝ}

/-- The loss of the local readings is paid by the damage of the panel. -/
theorem lost_damage (hν : IsFreeBoundaryState betaChi ν) (hR : R < 16) (hC : 0 ≤ C)
    (hf : Window f R) (hh : Window h R) : ∃ A : ℝ, 0 ≤ A ∧ ∀ (S : Arrival) (v : ℕ) (hS : S.Ready M v),
      width ν p v ≤ C * Qualification.amplitude ν (2^v) → ∀ r : S.I → ℝ, 0 ≤ r → r ≤ S.q →
        (medium hν v S hS.nonneg).lost R f h r ≤
          ENNReal.ofReal (A / ((((2:ℝ)^v)^3)^2 * axial ν (2^v))) * S.fine ν p v r := by
  obtain ⟨F,hF,hfF⟩ := Long.Cone.Order.Window.bounded hf
  obtain ⟨H,hH,hhH⟩ := Long.Cone.Order.Window.bounded hh
  refine ⟨F+F*H*C,by positivity,fun S v hS hw r hr hq => ?_⟩
  set N := medium hν v S hS.nonneg with hN
  have hV : (0:ℝ) < ((2:ℝ)^v)^3 := by positivity
  have hU : 0 < axial ν (2^v) := N.unit_pos
  have hT := Qualification.amplitude_pos hν (2^v)
  have hd := duration_pos hν p v
  have hin {g : Space → ℝ} (hg : Window g R) (z : S.I) (hz : z ∉ S.panel v) :
      g (place v S.o (S.loc z)) = 0 := hg.outside _ (not_le.mp fun h => hz (place_panel hR h))
  have hwithin : (N.within R : Finset S.I) ⊆ S.panel v := fun y hy =>
    place_panel hR (N.mem_within.mp hy)
  have hgap := gap_damage S.graph (f := fun b => f (place v S.o (S.loc b)))
    (h := fun b => h (place v S.o (S.loc b))) hr hq hS.upper hF.le hH.le (fun _ => hfF _)
    (fun _ => hhH _) (fun _ => hh.nonneg _) (hin hf) (hin hh) hwithin hd
    (mul_pos hV hT) hC (by
      rw [duration]
      have := mul_le_mul_of_nonneg_left hw hV.le
      linarith only [this])
  have hterm (y : S.I) : ((N.one f N.q y - N.one f r y) + (N.two f h N.q y - N.two f h r y)) /
      N.volume = (((near S.graph S.q y fun b => f (place v S.o (S.loc b))) -
        near S.graph r y fun b => f (place v S.o (S.loc b))) +
        ((cross S.graph S.q y (fun b => f (place v S.o (S.loc b))) fun b => h (place v S.o (S.loc b))) -
          cross S.graph r y (fun b => f (place v S.o (S.loc b))) fun b => h (place v S.o (S.loc b))) /
            (((2:ℝ)^v)^3 * Qualification.amplitude ν (2^v))) /
              ((((2:ℝ)^v)^3)^2 * axial ν (2^v)) := by
    change ((near S.graph S.q y (fun b => f (place v S.o (S.loc b))) / (((2:ℝ)^v)^3 * axial ν (2^v)) -
      near S.graph r y (fun b => f (place v S.o (S.loc b))) / (((2:ℝ)^v)^3 * axial ν (2^v))) +
      (cross S.graph S.q y (fun b => f (place v S.o (S.loc b))) (fun b => h (place v S.o (S.loc b))) /
          ((((2:ℝ)^v)^3)^2 * axial ν (2^v) * Qualification.amplitude ν (2^v)) -
        cross S.graph r y (fun b => f (place v S.o (S.loc b))) (fun b => h (place v S.o (S.loc b))) /
          ((((2:ℝ)^v)^3)^2 * axial ν (2^v) * Qualification.amplitude ν (2^v)))) / ((2:ℝ)^v)^3 = _
    field_simp
  have hnn (y : S.I) : 0 ≤ ((N.one f N.q y - N.one f r y) + (N.two f h N.q y - N.two f h r y)) /
      N.volume := by
    refine div_nonneg (add_nonneg (sub_nonneg.mpr (N.one_mono hf.nonneg hq y))
      (sub_nonneg.mpr (N.two_mono hf.nonneg hh.nonneg hr hq y))) N.volume_pos.le
  have hU₂ : 0 < (((2:ℝ)^v)^3)^2 * axial ν (2^v) := mul_pos (pow_pos hV 2) hU
  have hlost : N.lost R f h r = ENNReal.ofReal (∑ y ∈ (N.within R : Finset S.I),
      ((N.one f N.q y - N.one f r y) + (N.two f h N.q y - N.two f h r y)) / N.volume) :=
    (ENNReal.ofReal_sum_of_nonneg fun y _ => hnn y).symm
  rw [hlost,Arrival.fine,← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (mul_le_mul_of_nonneg_left
    (Chain.damage_le_harm S.graph (hq.trans hS.upper) _ _ _) (by positivity)))
  have hsum := Finset.sum_congr (s₁ := (N.within R : Finset S.I)) rfl fun y _ => hterm y
  refine hsum.le.trans ?_
  rw [← Finset.sum_div,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hgap hU₂.le

variable {v : ℕ → ℕ} {S : ℕ → Arrival} {𝒰 : Filter ℕ} [𝒰.NeBot] {η : ℝ}

/-- A vanishing relative damage makes the loss of the local readings vanish. -/
theorem source_lost (hν : IsFreeBoundaryState betaChi ν) (hj : Harmonic.Limit.Joint ν η atTop v)
    (hη : 0 ≤ η) (hu : 𝒰 ≤ atTop) (hR : R < 16) (hC : 0 ≤ C) (hS : ∀ i, (S i).Ready M (v i))
    (hw : ∀ᶠ i in 𝒰, width ν p (v i) ≤ C * Qualification.amplitude ν (2^(v i)))
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in 𝒰, (S i).Small ν p (v i) ε) (hf : Window f R)
    (hh : Window h R) : Tendsto (fun i => final (S i).graph
      (fun x => ENNReal.ofReal (active (v i) (S i) x)) [] (onPanel (S i) (v i))
        ((medium hν (v i) (S i) (hS i).nonneg).lost R f h) (S i).q) 𝒰 (𝓝 0) := by
  obtain ⟨A,hA,ha⟩ := lost_damage (M := M) (p := p) hν hR hC hf hh
  have hmass := (Harmonic.Volume.unit_mass hj hη).mono_left hu
  set m := Harmonic.Volume.mass ν atTop v 1
  have hm : 0 ≤ m := ge_of_tendsto hmass (.of_forall fun i =>
    div_nonneg (boxSum_pos hν _).le (mul_pos (by positivity)
      (Harmonic.Pair.positive hν .magnetic _)).le)
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  have hδ' : min δ 1 ≠ ⊤ := (min_lt_of_right_lt ENNReal.one_lt_top).ne
  have hδp := ENNReal.toReal_pos (lt_min hδ one_pos).ne' hδ'
  set ε := (min δ 1).toReal / ((A+1)*(m+1))
  have hε : 0 < ε := by positivity
  filter_upwards [hw,he ε hε,hmass.eventually (gt_mem_nhds (lt_add_one m))] with i h₁ h₂ h₃
  have hrow := (hS i).row_pos
  have hU : 0 < axial ν (2^(v i)) := Harmonic.Pair.positive hν .magnetic _
  have hV : (0:ℝ) < ((2:ℝ)^(v i))^3 := by positivity
  have hfm : Measurable ((S i).fine ν p (v i)) := (Chain.continuous_harm ..).measurable.ennreal_ofReal
  have hb := boxSum_pos hν (2^(v i))
  calc _ ≤ final (S i).graph (fun x => ENNReal.ofReal (active (v i) (S i) x)) []
        (onPanel (S i) (v i)) (fun r => ENNReal.ofReal (A / ((((2:ℝ)^(v i))^3)^2 *
          axial ν (2^(v i)))) * (S i).fine ν p (v i) r) (S i).q :=
        final_mono _ (hS i).nonneg fun r hr hq => ha (S i) (v i) (hS i) h₁ r hr hq
    _ = ENNReal.ofReal (A / ((((2:ℝ)^(v i))^3)^2 * axial ν (2^(v i)))) *
        (ENNReal.ofReal ((S i).row (v i))⁻¹ * (S i).loss ν p (v i)) := by
        rw [final_scale _ hfm,source_law hfm]
        rfl
    _ ≤ ENNReal.ofReal (A / ((((2:ℝ)^(v i))^3)^2 * axial ν (2^(v i)))) *
        (ENNReal.ofReal ((S i).row (v i))⁻¹ *
          ENNReal.ofReal (ε * Long.Margin.bulk ν (v i) * (S i).row (v i))) :=
        mul_le_mul_right (mul_le_mul_right h₂ _) _
    _ = ENNReal.ofReal (A * ε * (boxSum ν (2^(v i)) / (((2:ℝ)^(v i))^3 * axial ν (2^(v i))))) := by
        rw [← ENNReal.ofReal_mul (inv_pos.mpr hrow).le,← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [Long.Margin.bulk]
        push_cast
        field_simp
    _ ≤ ENNReal.ofReal (min δ 1).toReal := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc A * ε * _ ≤ (A+1) * ε * (m+1) := by
              gcongr
              linarith only
          _ = (min δ 1).toReal := by simp only [ε]; field_simp
    _ ≤ δ := (ENNReal.ofReal_toReal hδ').le.trans (min_le_left _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Local
end
