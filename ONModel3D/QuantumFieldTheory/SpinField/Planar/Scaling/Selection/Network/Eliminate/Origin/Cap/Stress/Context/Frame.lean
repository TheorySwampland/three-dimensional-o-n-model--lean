module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Defect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Conserve
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The unit frame around one mark. The mark sits near a base point away from
the origin, and one stress entry sits in a shell around it. Their products
have a common price at all small scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open QFTInfra.Foundation QFTInfra.CFT Critical NonGaussian MeasureTheory Filter Metric
open Critical.Interaction (Scales)
open Equator.Rigid (Measured Growth normalizedKernel normalized_twoPoint)
open Planar.Stress (magneticExtension)
open Planar.Stress.Insertion.Radial (Primary)
open Planar.Stress.Insertion.Radial.Mirror (gap_above)
open Planar.Stress.Visible.Spin (Family)
open Planar.Stress.Fixed (Observable)
open Mobius Mobius.Table
open Selection.Letter.Packet.Field.Radial
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {Δ R₀ : ℝ} {s : System Q Δ} {T : Family (Primary (magneticExtension (normalizedKernel Q)) Δ 3)}
    {W : Fin 3 → Fin 3 → Table} {κ M δ K : ℝ} {m : Mesh ν F p Q R₀} {X : ℕ → Observable} {U : Ultrafilter ℕ}
    {Λ : Table →ₗ[ℝ] ℝ} {hν : IsFreeBoundaryState betaChi ν}

/-- The radius of the small balls. -/
def small : ℝ := unit/2^21

/-- The largest shift of the mark. -/
def reach : ℝ := unit/4096

theorem small_pos : 0 < small := by have := unit_pos; unfold small; positivity

theorem reach_pos : 0 < reach := by have := unit_pos; unfold reach; positivity

/-- The shell around the base point. -/
def shell : Set (Point 2) := closedBall base (unit/512) \ ball base (unit/1024)

theorem shell_compact : IsCompact shell := (isCompact_closedBall _ _).diff isOpen_ball

theorem base_norm : ‖base‖ = unit/256 := by
  have hu := unit_pos
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_) ?_
  · exact (Real.norm_of_nonneg (by positivity : 0 ≤ unit/256)).le
  · have h := norm_le_pi_norm base 0
    rwa [show base 0 = unit/256 from rfl,Real.norm_of_nonneg (by positivity)] at h

theorem radius_le (x : Point 2) : radius x ≤ 2*‖x‖ := by
  have h (j : Fin 3) : x j ^ 2 ≤ ‖x‖^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm x j) 2
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  change ∑ j : Fin 3, x j ^ 2 ≤ _
  rw [Fin.sum_univ_three]
  nlinarith only [h 0,h 1,h 2,norm_nonneg x]

/-- Points near the base stay in the punctured unit frame. -/
theorem near_base {x : Point 2} (hx : dist x base ≤ unit/512 + 2*small) : x ∈ Inner (0 : Point 2) (unit/32) := by
  have hu := unit_pos
  have hs : small ≤ unit/4096 := by unfold small; exact div_le_div_of_nonneg_left hu.le (by norm_num) (by norm_num)
  refine ⟨fun h => ?_,?_⟩
  · rw [h,dist_zero_left,base_norm] at hx
    linarith only [hx,hs,hu]
  · rw [sub_zero]
    have h₁ : ‖x‖ ≤ dist x base + ‖base‖ := by
      rw [dist_eq_norm]
      calc
        ‖x‖ = ‖(x - base) + base‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    rw [base_norm] at h₁
    refine (radius_le x).trans_lt ?_
    linarith only [h₁,hx,hs,hu]

theorem reach_near {v : Point 2} (hv : dist v base ≤ reach) : dist v base ≤ unit/512 := by
  have hu := unit_pos
  refine hv.trans ?_
  unfold reach
  linarith only [hu]

theorem shell_apart {y v : Point 2} (hy : y ∈ shell) (hv : dist v base ≤ reach) : 1000*small < dist y v := by
  have hu := unit_pos
  have h₁ : unit/1024 ≤ dist y base := not_lt.mp hy.2
  have h₂ := dist_triangle y v base
  unfold reach at hv
  unfold small
  linarith only [h₁,h₂,hv,hu]

include s in
/-- The tables of the stress in small balls, together with all their images. -/
theorem template_moved (hS : IsRawField F) (hp : p ≠ 0) (hw : Measured ν F p) (hQ : Q ∈ clusterLaws ν F p)
    (hs : Scales Q Δ) (h : Templates hν F p s T W κ M δ) {r : ℝ} (hr : 0 < r) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ i j e, 0 < e → e ≤ r/(8*unit) → Table.Moved hν F p Q Δ (scaled Δ e (W i j)) 0 r A := by
  have hu := unit_pos
  obtain ⟨_,hgrow⟩ := Growth.of_twist hν Current.bounded_twist
  have hU := normalized_twoPoint hν hS hp hQ (hgrow.unit hν hS hp hQ) hs
  obtain ⟨d,hd,_,hgap⟩ := gap_above s.geometry.conformal s.geometry.bounded (s.finite 4)
  obtain ⟨C,hC,hc⟩ := moved_power hν (b := 3) (by norm_num)
  have hin (i j) : W i j ∈ Clean (Inner 0 unit) := clean_mono (inner_mono (by linarith only [hu])) (h.clean i j)
  choose m hm using fun i j => moved_exists (hν := hν) hS hp hw hQ hU (clean_mono (inner_ball 0 unit) (hin i j))
  let z (i j : Fin 3) := ‖Table.state (normalizedKernel Q) Δ (W i j)‖
  let B := ∑ i, ∑ j, C*(|m i j| + 3*z i j)*(unit/r)^(3:ℝ)
  have hterm (i j) : 0 ≤ C*(|m i j| + 3*z i j)*(unit/r)^(3:ℝ) := by unfold z; positivity
  refine ⟨B,Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hterm i j,fun i j e he he' => ?_⟩
  have h₀ : C*(|m i j| + 3*z i j)*(unit/r)^(3:ℝ) ≤ B :=
    (Finset.single_le_sum (f := fun j => C*(|m i j| + 3*z i j)*(unit/r)^(3:ℝ)) (fun j _ => hterm i j)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, C*(|m i j| + 3*z i j)*(unit/r)^(3:ℝ))
        (fun i _ => Finset.sum_nonneg fun j _ => hterm i j) (Finset.mem_univ i))
  let t := r/(e*unit)
  have hteq : e*(t*unit) = r := by unfold t; field_simp
  have ht : 8 ≤ t := by
    refine (le_div_iff₀ (by positivity)).mpr ?_
    have := (le_div_iff₀ (by positivity : 0 < 8*unit)).mp he'
    linarith only [this]
  have h₁ := hc hS hp hQ s (abs_nonneg (m i j)) (by positivity) (hin i j) ((hm i j).mono (le_abs_self _))
    (falls_table s hd hgap (T i j).property.1 (h.low i j)) t ht (by rw [mul_zero]; exact zero_le_one)
  have h₂ := (h₁.zoom (v := 0) he (clean_mono (inner_wide
    (le_mul_of_one_le_left hu.le (by linarith only [ht]))) (hin i j))).smul (e^(3:ℝ))⁻¹
  have hep : 0 < e^(3:ℝ) := Real.rpow_pos_of_pos he _
  rw [zoom_zero,smul_zero,add_zero,hteq,abs_of_pos (inv_pos.mpr hep)] at h₂
  refine h₂.mono (le_trans (le_of_eq ?_) h₀)
  have h₃ : t^(3:ℝ) = (e^(3:ℝ))⁻¹ * ((unit/r)^(3:ℝ))⁻¹ := by
    rw [← Real.inv_rpow he.le,← Real.inv_rpow (by positivity),← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    unfold t
    field_simp
  rw [h₃]
  field_simp
  rfl

/-- All marks in small balls. -/
theorem seed_moved (S : Scene hν s T W κ M δ m X U K Λ) {r : ℝ} (hr : 0 < r) :
    ∃ A e₀ : ℝ, 0 ≤ A ∧ 0 < e₀ ∧ ∀ e, 0 < e → e ≤ e₀ → ∀ μ : Mark,
      seed Δ W e μ ∈ Clean (Ball 0 r) ∧ seed Δ W e μ ∈ Clean (ball 0 r) ∧
        Table.Moved hν F p Q Δ (seed Δ W e μ) 0 r A ∧ Priced hν F p Q (seed Δ W e μ) r A := by
  have hu := unit_pos
  obtain ⟨_,hgrow⟩ := Growth.of_twist hν Current.bounded_twist
  have hU := normalized_twoPoint hν S.raw S.probe S.cluster (hgrow.unit hν S.raw S.probe S.cluster) S.scales
  obtain ⟨A₁,hA₁,h₁⟩ := template_moved (s := s) S.raw S.probe S.measured S.cluster S.scales S.templates hr
  obtain ⟨A₂,hA₂,h₂⟩ := leg_moved hν S.raw S.probe S.measured S.cluster hU
  obtain ⟨A₃,hA₃,h₃⟩ := seed_price S.raw S.probe S.cluster S.templates hr
  have hrp : 0 < r^Δ := Real.rpow_pos_of_pos hr _
  refine ⟨A₁ + (r^Δ)⁻¹*A₂ + A₃,min (r/(8*unit)) (r/4),by positivity,lt_min (by positivity) (by positivity),
    fun e he he' μ => ?_⟩
  have h₄ := h₃ e he (by linarith only [he'.trans (min_le_right _ _),hr]) μ
  have hc : Table.Moved hν F p Q Δ (seed Δ W e μ) 0 r (A₁ + (r^Δ)⁻¹*A₂) ∧ seed Δ W e μ ∈ Clean (Ball 0 r) := by
    cases μ with
    | inl l =>
      constructor
      · have h₅ := (h₂ l 0 0 r hr (by rw [sub_zero]; simp [radius]; positivity)).smul (r^Δ)⁻¹
        rw [inv_smul_smul₀ hrp.ne',abs_of_pos (inv_pos.mpr hrp)] at h₅
        exact h₅.mono (le_add_of_nonneg_left hA₁)
      · refine clean_leg l ?_
        change radius (0 - 0 : Point 2) < r
        simpa [radius] using hr
    | inr j =>
      constructor
      · exact (h₁ j.1 j.2 e he (he'.trans (min_le_left _ _))).mono (le_add_of_nonneg_right (by positivity))
      · refine clean_mono (inner_wide ?_) (clean_scaled he (clean_mono (inner_mono (by linarith only [hu]))
          (S.templates.clean j.1 j.2)))
        have h₅ := he'.trans (min_le_right _ _)
        have h₆ := mul_le_of_le_one_right he.le (show unit ≤ 1 by unfold unit; norm_num)
        linarith only [h₅,h₆,hr]
  exact ⟨hc.2,h₄.1,hc.1.mono (le_add_of_nonneg_right hA₃),h₄.2.mono (le_add_of_nonneg_left (by positivity))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
