module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Template.Cover
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Finite tables at all small scales with one common low part of energy
three. Their price at a wall of distance `L` is of order `L⁻³`, and two of
them differ by a higher power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open QFTInfra.Foundation QFTInfra.CFT Critical NonGaussian MeasureTheory Filter Metric
open Critical.Interaction (Scales)
open Stress (magneticExtension)
open Stress.Insertion.Radial (UnitRadius Space Band Eigen)
open Stress.Insertion.Radial.Mirror (gap_above)
open Equator.Rigid (Measured Growth normalizedKernel normalized_twoPoint)
open Mobius Mobius.Table
open Selection.Letter.Packet.Field.Radial
open Uniqueness.Rank.Radial.Wall.Read (space)
open Thermal.Infrared.Energy (cut)
open scoped Topology

/-- The table of energy three at the scale `e`. -/
def scaled (Δ e : ℝ) (W : Table) : Table := (e^(3:ℝ))⁻¹ • stretch Δ e W

variable {Q : FieldLaw 2} {Δ : ℝ} {W : Table}

theorem inner_unit_ball {r r' : ℝ} (h : r ≤ r') : Inner (0 : Point 2) r ⊆ ball 0 r' := by
  rintro x ⟨_,hx : radius (x - 0) < r⟩
  rw [mem_ball,dist_eq_norm]
  exact (Current.Multiple.norm_le_radius (x - 0)).trans_lt (hx.trans_le h)

theorem clean_scaled {e : ℝ} (he : 0 < e) (hW : W ∈ Clean (Inner 0 unit)) :
    scaled Δ e W ∈ Clean (Inner 0 (e*unit)) := Submodule.smul_mem _ _ (clean_stretch he hW)

theorem stretch_scaled {e l : ℝ} (he : 0 < e) (hl : 0 < l) (W : Table) :
    stretch Δ e (scaled Δ l W) = e^(3:ℝ) • scaled Δ (e*l) W := by
  have h : stretch Δ e (stretch Δ l W) = stretch Δ (e*l) W := by
    rw [stretch,stretch,stretch,push_push,Real.mul_rpow he.le hl.le]
    have h₁ : ((fun x : Point 2 => e • x) ∘ fun x => l • x) = fun x => (e*l) • x :=
      funext fun x => smul_smul e l x
    rw [h₁]
    simp only [mul_comm (l^Δ)]
  have hp : 0 < e^(3:ℝ) := Real.rpow_pos_of_pos he _
  rw [scaled,scaled,map_smul,h,smul_smul,Real.mul_rpow he.le hl.le,mul_inv,mul_inv_cancel_left₀ hp.ne']

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest}

/-- The prices of the tables of all scales. -/
theorem scaled_price_of_fixed (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField F) (hp : p ≠ 0)
    (hf : ∀ t, Equator.Orbit.timeAct p t Q = Q) (hQ : Q ∈ clusterLaws ν F p) (hs : Scales Q Δ) (s : System Q Δ)
    {v : space Q Δ} (hv : Eigen (magneticExtension (normalizedKernel Q)) Δ 3 v)
    (hW : W ∈ Clean (Inner 0 unit)) (hx : cut s.geometry.conformal s.geometry.bounded 3
      (Table.state (normalizedKernel Q) Δ W) = v) :
    ∃ M δ : ℝ, 0 < M ∧ 0 < δ ∧
      (∀ e : ℝ, 0 < e → ∀ L, 2*e < L → Priced hν F p Q (scaled Δ e W) L (M/L^(3:ℝ))) ∧
      ∀ e e' : ℝ, 0 < e' → e' ≤ e → ∀ L, 2*e < L →
        Priced hν F p Q (scaled Δ e W - scaled Δ e' W) L (M*e^δ/L^(3+δ)) := by
  obtain ⟨_,hgrow⟩ := Growth.of_twist hν Current.bounded_twist
  have hU := normalized_twoPoint hν hS hp hQ (hgrow.unit hν hS hp hQ) hs
  obtain ⟨δ,hδ,_,hgap⟩ := gap_above s.geometry.conformal s.geometry.bounded (s.finite 4)
  obtain ⟨C₁,hC₁,h₁⟩ := rest_power hν (b := 3) (by norm_num)
  obtain ⟨C₂,hC₂,h₂⟩ := rest_power hν (b := 3+δ) (by linarith)
  obtain ⟨C₃,hC₃,h₃⟩ := moved_power hν (b := 3) (by norm_num)
  have hball : W ∈ Clean (Ball 0 unit) := clean_mono (inner_ball 0 unit) hW
  have hone : W ∈ Clean (ball 0 1) := clean_mono (inner_unit_ball (by unfold unit; norm_num)) hW
  obtain ⟨m₁,hm₁⟩ := moved_exists_of_fixed (hν := hν) hS hp hf hQ hU hball
  obtain ⟨m₂,hm₂⟩ := priced hν hS hp hQ one_pos hone
  let m := |m₁| + |m₂|
  have hm : 0 ≤ m := by positivity
  have hm₁' : Moved hν F p Q Δ W 0 unit m := hm₁.mono ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
  have hm₂' : Priced hν F p Q W 1 m := hm₂.mono ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))
  let z := ‖Table.state (normalizedKernel Q) Δ W‖
  have hz : 0 ≤ z := norm_nonneg _
  have hW₁ : W ∈ Clean (Inner 0 1) := clean_mono (inner_mono (by unfold unit; norm_num)) hW
  let A := C₁*(m+3*z)
  have hA : 0 ≤ A := by positivity
  have hbase (L : ℝ) (hL : 2 < L) : Priced hν F p Q W L (A/L^(3:ℝ)) :=
    h₁ hS hp hQ s hm (by positivity) le_rfl hW hm₁' hm₂' (falls_table s hδ hgap hv hx) L hL (by rw [mul_zero]; exact zero_le_one)
  have hfirst (e : ℝ) (he : 0 < e) (L : ℝ) (hL : 2*e < L) : Priced hν F p Q (scaled Δ e W) L (A/L^(3:ℝ)) := by
    have hLe : 2 < L/e := (lt_div_iff₀ he).mpr hL
    have hpos : 0 < L/e := by linarith only [hLe]
    have h₄ := (Priced.stretch_of_fixed hν hS hp hf hQ hU hpos he
      (clean_mono (ball_subset_ball (by linarith only [hLe])) hone) (hbase _ hLe)).smul (e^(3:ℝ))⁻¹
    have hep : 0 < e^(3:ℝ) := Real.rpow_pos_of_pos he _
    have hL₀ : 0 < L := by linarith only [he,hL]
    rw [mul_div_cancel₀ L he.ne',abs_of_pos (inv_pos.mpr hep),Real.div_rpow hL₀.le he.le] at h₄
    refine h₄.mono (le_of_eq ?_)
    field_simp
  -- a difference of remote scales, in the unit frame
  let D := C₂*((m + C₃*(m+3*z)) + (m + A) + 4*z)
  have hD : 0 ≤ D := by positivity
  have hfar (l : ℝ) (hl : 0 < l) (hl' : l ≤ 1/8) (L : ℝ) (hL : 2 < L) :
      Priced hν F p Q (W - scaled Δ l W) L (D/L^(3+δ)) := by
    have hlp : 0 < l^(3:ℝ) := Real.rpow_pos_of_pos hl _
    have hli : 8 ≤ l⁻¹ := by
      rw [← one_div]
      exact (le_div_iff₀ hl).mpr (by linarith only [hl'])
    have hlu : UnitRadius l := ⟨hl,by linarith only [hl']⟩
    have hZ : W - scaled Δ l W ∈ Clean (Inner 0 unit) := Submodule.sub_mem _ hW
      (clean_mono (inner_mono (mul_le_of_le_one_left unit_pos.le hlu.2)) (clean_scaled hl hW))
    have hmove : Moved hν F p Q Δ (scaled Δ l W) 0 unit (C₃*(m+3*z)) := by
      have h₄ := h₃ hS hp hQ s hm (by positivity) hW hm₁' (falls_table s hδ hgap hv hx) l⁻¹ hli
        (by rw [mul_zero]; exact zero_le_one)
      have h₅ := (h₄.zoom (v := 0) hl (clean_mono (inner_wide
        (le_mul_of_one_le_left unit_pos.le (by linarith only [hli]))) hW)).smul (l^(3:ℝ))⁻¹
      rw [zoom_zero,smul_zero,add_zero,mul_inv_cancel_left₀ hl.ne',abs_of_pos (inv_pos.mpr hlp),
        Real.inv_rpow hl.le,div_inv_eq_mul,mul_comm (C₃*(m+3*z)),inv_mul_cancel_left₀ hlp.ne'] at h₅
      exact h₅
    have hmoved : Moved hν F p Q Δ (W - scaled Δ l W) 0 unit ((m + C₃*(m+3*z)) + (m + A)) := by
      have h₄ := hm₁'.add (hmove.smul (-1))
      rw [neg_one_smul,← sub_eq_add_neg,abs_neg,abs_one,one_mul] at h₄
      exact h₄.mono (le_add_of_nonneg_right (by positivity))
    have hpriced : Priced hν F p Q (W - scaled Δ l W) 1 ((m + C₃*(m+3*z)) + (m + A)) := by
      have h₄ := hm₂'.add ((hfirst l hl 1 (by linarith only [hl'])).smul (-1))
      rw [neg_one_smul,← sub_eq_add_neg,abs_neg,abs_one,one_mul,Real.one_rpow,div_one] at h₄
      exact h₄.mono (le_add_of_nonneg_left (by positivity))
    exact h₂ hS hp hQ s (by positivity) (by positivity) le_rfl hZ hmoved hpriced
      (falls_difference s hδ hgap hv hW₁ hx hlu) L hL (by rw [mul_zero]; exact zero_le_one)
  have hsecond (e e' : ℝ) (he' : 0 < e') (h : e' ≤ e/8) (L : ℝ) (hL : 2*e < L) :
      Priced hν F p Q (scaled Δ e W - scaled Δ e' W) L (D*e^δ/L^(3+δ)) := by
    have he : 0 < e := by linarith only [he',h]
    have hLe : 2 < L/e := (lt_div_iff₀ he).mpr hL
    have hL₀ : 0 < L := by linarith only [he,hL]
    have hl : 0 < e'/e := div_pos he' he
    have hl₁ : e'/e ≤ 1/8 := (div_le_iff₀ he).mpr (by linarith only [h])
    have hin : W - scaled Δ (e'/e) W ∈ Clean (ball 0 (L/e)) :=
      Submodule.sub_mem _ (clean_mono (ball_subset_ball (by linarith only [hLe])) hone)
        (clean_mono (inner_unit_ball (by
          have := mul_le_of_le_one_left unit_pos.le (show e'/e ≤ 1 by linarith only [hl₁])
          have hu : unit ≤ 1 := by unfold unit; norm_num
          linarith only [this,hu,hLe])) (clean_scaled hl hW))
    have h₄ := (Priced.stretch_of_fixed hν hS hp hf hQ hU (by linarith only [hLe]) he hin
      (hfar _ hl hl₁ _ hLe)).smul (e^(3:ℝ))⁻¹
    have hep : 0 < e^(3:ℝ) := Real.rpow_pos_of_pos he _
    have hback : (e^(3:ℝ))⁻¹ • stretch Δ e (W - scaled Δ (e'/e) W) = scaled Δ e W - scaled Δ e' W := by
      rw [map_sub,stretch_scaled he hl,mul_div_cancel₀ e' he.ne',smul_sub,inv_smul_smul₀ hep.ne']
      rfl
    rw [hback,mul_div_cancel₀ L he.ne',abs_of_pos (inv_pos.mpr hep),Real.div_rpow hL₀.le he.le,
      Real.rpow_add he] at h₄
    refine h₄.mono (le_of_eq ?_)
    field_simp
  refine ⟨A+2*D+1,δ,by positivity,hδ,fun e he L hL => ?_,fun e e' he' h L hL => ?_⟩
  · have hL₀ : 0 < L := by linarith only [he,hL]
    exact (hfirst e he L hL).mono (div_le_div_of_nonneg_right (by linarith only [hD])
      (Real.rpow_nonneg hL₀.le _))
  have he : 0 < e := he'.trans_le h
  have hL₀ : 0 < L := by linarith only [he,hL]
  have h₄ := hsecond e (e'/8) (by linarith only [he']) (by linarith only [h]) L hL
  have h₅ := (hsecond e' (e'/8) (by linarith only [he']) le_rfl L (by linarith only [h,hL])).smul (-1)
  have h₆ := h₄.add h₅
  have h₇ : scaled Δ e W - scaled Δ (e'/8) W + (-1:ℝ) • (scaled Δ e' W - scaled Δ (e'/8) W) =
      scaled Δ e W - scaled Δ e' W := by
    rw [neg_one_smul]
    abel
  rw [h₇,abs_neg,abs_one,one_mul,← add_div] at h₆
  refine h₆.mono (div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hL₀.le _))
  have h₈ : e'^δ ≤ e^δ := Real.rpow_le_rpow he'.le h hδ.le
  have h₉ : 0 ≤ e^δ := Real.rpow_nonneg he.le _
  have h₀ := mul_le_mul_of_nonneg_left h₈ hD
  have h₁₀ := mul_nonneg hA h₉
  linarith only [h₀,h₁₀,h₉]

theorem scaled_price (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField F) (hp : p ≠ 0)
    (hw : Measured ν F p) (hQ : Q ∈ clusterLaws ν F p) (hs : Scales Q Δ) (s : System Q Δ)
    {v : space Q Δ} (hv : Eigen (magneticExtension (normalizedKernel Q)) Δ 3 v)
    (hW : W ∈ Clean (Inner 0 unit)) (hx : cut s.geometry.conformal s.geometry.bounded 3
      (Table.state (normalizedKernel Q) Δ W) = v) :
    ∃ M δ : ℝ, 0 < M ∧ 0 < δ ∧
      (∀ e : ℝ, 0 < e → ∀ L, 2*e < L → Priced hν F p Q (scaled Δ e W) L (M/L^(3:ℝ))) ∧
      ∀ e e' : ℝ, 0 < e' → e' ≤ e → ∀ L, 2*e < L →
        Priced hν F p Q (scaled Δ e W - scaled Δ e' W) L (M*e^δ/L^(3+δ)) :=
  scaled_price_of_fixed hν hS hp (hw.fixed hν hS hp hQ) hQ hs s hv hW hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
