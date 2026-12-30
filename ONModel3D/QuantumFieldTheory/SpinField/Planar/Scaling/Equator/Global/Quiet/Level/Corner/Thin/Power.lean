module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Thin.Box
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Source
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A shallow aperture in a square has a cost bounded by any power
of the thickness below one. In particular a quadratic thickness gives
a charge of smaller order than the original displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Thin

open Set Real Filter MeasureTheory Metric
open StatisticalMechanics
open NonGaussian (betaChi)
open Loop.Time Loop.Time.Lower
open Arm.Slot.Step.Jump
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Isolated
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Geometry.Pulse (rectangle open_rectangle bounded_rectangle)
open UniqueCFT.Geometry.Wedge (Net)
open UniqueCFT.Entropy.Pulse (planeNet)
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {N : Net H} {M : Set ℂ → VonNeumannAlgebra H}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Filter Light.Index} [V.NeBot]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {W D W' D' w h K : ℝ}
    {X Y B C : Set ℂ}

open UniqueCFT.Modular.Inclusion (Ground)
open scoped Topology

variable {G : Ground H}

/-- The local charge used on each tilted plane. -/
def fee (G : Ground H) (w W d : ℝ) : ℝ≥0∞ :=
  chargeAt G.vacuum (planeNet G.net (Flat.bottom W W))
    (planeNet G.net (rectangle (-W) W W)).commutant (planeNet G.net (rectangle (-w) w d))

/-- A bound that is uniform in the depth of a shallow opening. -/
theorem box_power [TopologicalSpace.SeparableSpace H] (q : Lower.Source G t V)
    (hν : IsFreeBoundaryState betaChi ν) (ht : Tendsto t U atTop) (hV : V ≤ Light.mesh U)
    (hw : 0 < w) (hW : w < W) {α : ℝ} (hα : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ d in 𝓝[>] (0 : ℝ), fee G w W d ≤ ENNReal.ofReal (C * d ^ α) := by
  obtain ⟨R,hr,hR⟩ := exists_between hW
  have hr₀ := hw.trans hr
  obtain ⟨δ,K,hδ,hK,hk⟩ := Light.one_thin hν hw hr hα
  refine ⟨K / R ^ α,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr₀),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (mul_pos hδ hr₀))] with d hd hd₁ hd₂
  have hd' : 0 < d := hd
  have hd'' : d < R := hd₁
  refine box_charge hν ht hV q.unit q.planar q.rigid (q.circles 1 one_pos) q.outer q.pairs
    q.enlarged hr.le hd''.le hr₀ hr₀ hR hR ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr'
  refine (hk d r hd' (le_of_lt hd₂) hr').trans_eq ?_
  rw [Real.div_rpow hd'.le hr₀.le]
  ring

/-- A quadratic depth is negligible to first order. -/
def Boxes (G : Ground H) : Prop :=
  ∀ {w W c ε : ℝ}, 0 < w → w < W → 0 < c → 0 < ε →
    ∀ᶠ h in 𝓝[>] (0 : ℝ), fee G w W (c * h ^ 2) ≤ ENNReal.ofReal (ε*h)

theorem boxes [TopologicalSpace.SeparableSpace H] (q : Lower.Source G t V)
    (hν : IsFreeBoundaryState betaChi ν) (ht : Tendsto t U atTop) (hV : V ≤ Light.mesh U) :
    Boxes G := by
  intro w W c ε hw hW hc hε
  obtain ⟨C,hC,hb⟩ := box_power q hν ht hV hw hW (show (3:ℝ)/4 < 1 by norm_num)
  have hl : Tendsto (fun h : ℝ => c * h ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using ((show Continuous fun h : ℝ => c * h ^ 2 by fun_prop).continuousWithinAt
        (x := 0) (s := Ioi 0)).tendsto
    · filter_upwards [self_mem_nhdsWithin] with h hh
      have hh' : 0 < h := hh
      exact mul_pos hc (sq_pos_of_pos hh')
  have hu : Tendsto (fun h : ℝ => (C * c ^ ((3:ℝ)/4)) * h ^ ((1:ℝ)/2)) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (hi.rpow_const_nhds_zero (show (0:ℝ) < 1/2 by norm_num)).const_mul (C * c ^ ((3:ℝ)/4))
  filter_upwards [self_mem_nhdsWithin,hl.eventually hb,hu.eventually_lt_const hε] with h hh hf he
  have hh' : 0 < h := hh
  refine hf.trans (ENNReal.ofReal_le_ofReal (le_trans ?_ (mul_le_mul_of_nonneg_right he.le hh'.le)))
  rw [Real.mul_rpow hc.le (sq_nonneg _),← Real.rpow_natCast_mul hh'.le,
    show ((2:ℕ):ℝ) * (3/4) = (1:ℝ)/2 + 1 by norm_num,Real.rpow_add hh',Real.rpow_one]
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Thin
