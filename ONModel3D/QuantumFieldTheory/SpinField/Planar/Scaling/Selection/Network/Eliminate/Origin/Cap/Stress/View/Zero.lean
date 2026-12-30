module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Zero
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.View.Focus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A zero state contributes no response at a fixed law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open QFTInfra.Foundation QFTInfra.CFT Critical NonGaussian MeasureTheory Filter Metric
open Equator.Rigid (normalizedKernel)
open Planar.Stress (magneticExtension magneticExtension_spin)
open Planar.Stress.Insertion.Radial (Space Primary Eigen Good Word vector vector_eq_state)
open Planar.Stress.Insertion.Radial.Mirror (evaluate evaluate_smooth active values active_entry)
open Planar.Stress.WardFlux
open Planar.Stress.WardFlux.Single
open Planar.Stress.Visible.Spin (Family)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Thermal.Infrared.Energy (cut)
open Mobius Mobius.Table
open Selection.Letter.Packet.Field.Radial
open scoped Topology ContDiff RealInnerProductSpace

open Planar.Stress.Fixed (Observable)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {Δ R₀ : ℝ} {s : System Q Δ} {T : Family (Primary (magneticExtension (normalizedKernel Q)) Δ 3)}
    {W : Fin 3 → Fin 3 → Table} {κ M δ : ℝ}
    {Λ : Table →ₗ[ℝ] ℝ} {hν : IsFreeBoundaryState betaChi ν} {n : ℕ}

open Equator.Rigid (Growth normalized_twoPoint)
open Planar.Stress.Insertion.Radial.Mirror (gap_above)

variable {Y : Table} {R : ℝ}

/-- The spectral gap gives a positive power of the width in the wall price. -/
theorem View.zero_price (S : View hν F p s T W κ M δ R₀ Λ) (hR : 0 < R)
    (hY : Y ∈ Clean (Inner 0 unit))
    (h₀ : cut s.geometry.conformal s.geometry.bounded 3 (Table.state (normalizedKernel Q) Δ Y) = 0) :
    ∃ C b : ℝ, 0 < b ∧ ∀ e, 0 < e → 2*e < R → Priced hν F p Q (scaled Δ e Y) R (C*e^b) := by
  obtain ⟨_,hgrow⟩ := Growth.of_twist hν Current.bounded_twist
  have hU := normalized_twoPoint hν S.raw S.probe S.cluster (hgrow.unit hν S.raw S.probe S.cluster) S.scales
  obtain ⟨b,hb,_,hgap⟩ := gap_above s.geometry.conformal s.geometry.bounded (s.finite 4)
  obtain ⟨C,hC,h⟩ := rest_power hν (b := 3+b) (by linarith only [hb])
  have hone : Y ∈ Clean (ball 0 1) := clean_mono (inner_unit_ball (by unfold unit; norm_num)) hY
  obtain ⟨m₁,hm₁⟩ := moved_exists_of_fixed (hν := hν) S.raw S.probe S.fixed S.cluster hU
    (clean_mono (inner_ball 0 unit) hY)
  obtain ⟨m₂,hm₂⟩ := priced hν S.raw S.probe S.cluster one_pos hone
  let A := |m₁| + |m₂|
  let N := 2*‖Table.state (normalizedKernel Q) Δ Y‖
  have hA : 0 ≤ A := by unfold A; positivity
  have hN : 0 ≤ N := by unfold N; positivity
  have hf : Falls Q Δ (3+b) 0 N Y := by
    intro t _ ht
    have hz : Eigen (magneticExtension (normalizedKernel Q)) Δ 3 0 := by intro r _; simp
    simpa only [smul_zero,sub_zero] using high_flow s hb hgap hz h₀ ht
  refine ⟨C*(A+N)/R^(3+b),b,hb,fun e he he' => ?_⟩
  have hl := (lt_div_iff₀ he).mpr he'
  have hp := h S.raw S.probe S.cluster s hA hN le_rfl hY
    (hm₁.mono ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))))
    (hm₂.mono ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))) hf _ hl
    (by rw [mul_zero]; exact zero_le_one)
  have hs := (Priced.stretch_of_fixed hν S.raw S.probe S.fixed S.cluster hU (div_pos hR he) he
    (clean_mono (ball_subset_ball (by linarith only [hl])) hone) hp).smul (e^(3:ℝ))⁻¹
  have he₃ := Real.rpow_pos_of_pos he 3
  rw [mul_div_cancel₀ R he.ne',abs_of_pos (inv_pos.mpr he₃),Real.div_rpow hR.le he.le,Real.rpow_add he] at hs
  refine hs.mono (le_of_eq ?_)
  field_simp

theorem View.zero_response (S : View hν F p s T W κ M δ R₀ Λ) {x : Point 2} {z : Config 2 n}
    (hx : Free₀ R₀ (Fin.cons x z)) (η : Fin n → Mark) (hY : Y ∈ Clean (Inner 0 unit))
    (h₀ : cut s.geometry.conformal s.geometry.bounded 3 (Table.state (normalizedKernel Q) Δ Y) = 0) :
    Tendsto (fun e => Λ (place x (scaled Δ e Y) * array Δ W (fun _ => e) η z)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨R,hR⟩ := clearing hx
  obtain ⟨B,_,hB⟩ := S.focus_bound hR
  obtain ⟨C,b,hb,hC⟩ := S.zero_price hR.pos hY h₀
  have ht := (((Real.continuousAt_rpow_const 0 b (Or.inr hb.le)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0))).const_mul C).const_mul B
  rw [Real.zero_rpow hb.ne',mul_zero,mul_zero] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [Ioo_mem_nhdsGT (half_pos hR.pos)] with e he
  have he' : 2*e < R := by linarith only [he.2]
  have hsmall := mul_le_of_le_one_right he.1.le (show unit ≤ 1 by unfold unit; norm_num)
  have hc := clean_mono (inner_unit_ball (show e*unit ≤ R by linarith only [hsmall,he.1,he'])) (clean_scaled
    (Δ := Δ) he.1 hY)
  rw [Real.norm_eq_abs]
  exact (hB x (mem_closedBall_self hR.pos.le) η (fun _ => e) (fun _ => ⟨he.1,he'⟩)).bound hc (hC e he.1 he')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
