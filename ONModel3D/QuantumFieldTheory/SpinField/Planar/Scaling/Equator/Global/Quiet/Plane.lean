module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Chord
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Recovery.Straight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Exterior
import Mathlib.Tactic.Linarith

/-! The original plane at the susceptibility threshold supplies
both truncation estimates, with no premise on thin strips or tips. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet

open Filter Set MeasureTheory Real StatisticalMechanics
open scoped Topology
open NonGaussian (betaChi)
open Plane (entropy)
open Loop Loop.Probe

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {η : ℝ × ℝ → ℝ} {U B T α p z γ : ℝ} {t : ℕ → ℝ}

theorem plane_chord (hν : IsFreeBoundaryState betaChi ν)
    (hw : Weight η) (hn : 0 ≤ η) (hs : tsupport η ⊆ patch)
    (hT : 0 ≤ T) (hU : 0 < U) (hB : 0 < B) :
    let ρ := distribution hw hn
    ∃ A C : ℝ, 0 < A ∧ 0 ≤ C ∧
    ∀ u ∈ Icc U (π/2), ∀ b ∈ Ico B π, ∀ a ∈ Ioc 0 A, ∀ s : ℝ, ∀ n : ℕ,
      |test ρ T n s (pointRim (entropy ν) u a) - test ρ T n s (shoulders (entropy ν) b a)| ≤
        C*a :=
  fixed_chord (Plane.strip hν) (Plane.reflection hν) (Straight.Side.exterior hν)
    (Plane.box hν).exterior (by norm_num)
    (Shoulder.bound hν (by norm_num : (0:ℝ) < 3/4) (by norm_num))
    hT (Chart.label hw hn hs) (dominated hw hn hs) hU hB

theorem plane_costs (hν : IsFreeBoundaryState betaChi ν)
    (hc : Time.Recovery.Calm (entropy ν) α p z γ t)
    (hw : Weight η) (hn : 0 ≤ η) (hs : tsupport η ⊆ patch)
    (hT : 0 < T) (n : ℕ) :
    Costs (entropy ν) (distribution hw hn) t T n := by
  have hρ : ∀ᵐ κ ∂(distribution hw hn).toMeasure, κ ∈ Ioo (1/2:ℝ) 2 :=
    (Chart.label hw hn hs).mono fun _ h => ⟨lt_trans (by norm_num) h.1,h.2⟩
  refine costs (Plane.strip hν) (Plane.box hν).exterior hT.le (by norm_num)
    (Shoulder.affine_bound hν (by norm_num : (0:ℝ) < 3/4) (by norm_num))
    hρ (hc.straight hν hT) ?_
  intro u hu
  filter_upwards [Ioo_mem_nhdsGT pi_pos] with b hb
  obtain ⟨A,C,hA,_,h⟩ := plane_chord hν hw hn hs hT.le hu.1 hb.1
  refine ⟨C,?_⟩
  filter_upwards [Ioc_mem_nhdsGT hA] with a ha
  exact .of_forall fun i => h u ⟨le_rfl,hu.2⟩ b ⟨le_rfl,hb.2⟩ a ha (t i) n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet
