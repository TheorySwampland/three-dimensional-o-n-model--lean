module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Power.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Power.Auxiliary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Power.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Power.Trial
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At every prescribed order, the actual white shell experiment
retains its prescribed precision and its volume threshold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Power

open Filter Finset MeasureTheory StatisticalMechanics UniqueCFT.Entropy NonGaussian Critical
open Equator.Window.Ramp Equator.Window.Ramp.Shell
open Budget.Plan (Grid)
open Budget.Plan.Scale (sigma step epsilon)
open Budget.Plan.Pulse (allowance)
open Stress.Fixed.Construction.Mesh.Height.Minimum (cube)
open Stress.Fixed.Construction.Displacement.Report
open scoped ENNReal

variable {ν : Channel.State}

theorem input_of_origin (o : Origin ν) (k : ℕ)
    (hl : (k : ℝ) ≤ (o.l : ℝ) * o.d.α) : Input ν k := by
  have ht := Current.bounded_twist
  have hν := o.growth.free
  let κ := o.d.α / 2
  have hκ : 0 < κ := half_pos o.d.pos
  have hκ' : 8*κ ≤ epsilon o.α := by
    dsimp [κ]
    linarith only [Grid.magnetic_exponent o.narrow,o.d.pos]
  have hscale : o.d.α = 2 * κ := by dsimp [κ]; ring
  have hprobe := Budget.Plan.probes o.calibration ht o.finiteCover o.positive.le o.old
    o.growth o.a o.mesh o.fine o.depth o.wide o.l (o.transits _) o.finite
  obtain ⟨q,hq⟩ := draws ht o.growth o.a o.mesh o.fine (o.l*o.d.p+1+k) 4 o.transits
  refine ⟨o.l, κ, hκ, ?_⟩
  intro n hn M hM δ hδ
  let K := max (allowance o.C (Magnetic.clipOrder (sigma o.α (step o.J)) (k+2))) (24*M*o.C^2)
  let F := max 2 (2048 * o.d.C^2)
  have hF : 2 ≤ F := le_max_left _ _
  have hF' : 2048 * o.d.C^2 ≤ F := le_max_right _ _
  have hF₀ : 0 < F := zero_lt_two.trans_le hF
  let Z := max 1 (M * (4*slidingConstant))
  have hZ : 0 ≤ Z := zero_le_one.trans (le_max_left _ _)
  have he := eventually_replacement hν hM
    (shell_replacement o.growth o.a o.calibration o.mesh o.margin_le o.narrow hZ k)
  obtain ⟨z,hz⟩ := eventually_atTop.mp (Grid.eventually_mark o.growth.pos o.C K o.J)
  have hsetup := Problem.setup o.calibration o.d o.l 4 (K := 2) zero_le_two o.base
  have hcross := cross_le o.calibration o.d o.l q k (K := 2) zero_le_two
  refine ⟨F, hF₀, ?_⟩
  filter_upwards [hprobe, he, hq hδ, range_eventually o.power hM hδ, eventually_ge_atTop z,
    (tendsto_rpow_atTop hκ).eventually_ge_atTop 2, hsetup, hcross] with m hp hrep hdraw hm hzm hu hset hcr
  filter_upwards [hdraw, hset, eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (8*m))] with B hd hset' hB hB'
  intro g
  have hs := hset' g hm (hp g hB hm)
  constructor
  · exact fun u hu' => ENNReal.ofReal_le_ofReal ((hs.initial hn hu').trans (hm.initial hF'))
  intro i u huc
  obtain ⟨w⟩ := hd g i
  obtain ⟨hN,hbig,hbudget⟩ := hz _ (hzm.trans w.selected_ratio)
  have hrs := hrep w hB
  rw [hscale] at hrs
  have ht' := Magnetic.average_trial w k hν hB (zero_lt_one.trans_le hM) hm.one huc hN
    (le_max_left ..) (le_max_right ..) hκ' hbig hbudget
  have hav := CrossAvoids.of_avoids hm.one zero_le_two w.avoids
  have ha (t : ℝ) (hT : t ∈ Set.Icc (0:ℝ) 1) := hs.auxiliary i (update_mem huc i hT)
  refine ⟨w.t.Ω w.U, inferInstance, ⟨trialOfDraw w hm.one hκ hu hF huc hrs ht' ?_⟩⟩
  intro t hT
  let v := Function.update u i t
  have hv := update_mem huc i hT
  obtain ⟨L,R,hL,hR,h₁,h₂,eL,eR⟩ := ha t hT
  obtain ⟨h₃,h₄⟩ := g.bands hδ i
  refine ⟨L,R,hL.1.trans h₃,hR.1.trans h₄,
    ENNReal.ofReal_le_ofReal (eL.trans (auxiliary_error hm hl hF')),
    ENNReal.ofReal_le_ofReal (eR.trans (auxiliary_error hm hl hF')),?_⟩
  have hdist := w.t.chosen (J := g.J) (g.coreGap hδ i) w.width
  have hrel := hcr g hm hB hB' i v hv (w.t.law w.U) (w.t.A w.U)
    (fun ω => (hdist ω).trans w.center) hav L R hL hR h₁ h₂
  exact hrel.trans (ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right ((by norm_num : (1:ℝ) ≤ 2).trans hF)
      (pow_nonneg (zero_le_one.trans hm.one) _)))

/-- All fixed inverse powers of the precision are available on the
same true finite-volume model. -/
theorem average_free (hν : IsFreeBoundaryState betaChi ν) (k : ℕ) : Average ν k := by
  obtain ⟨o, hl⟩ := choose_origin hν k
  exact average_of_input (input_of_origin o k hl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Power
end
