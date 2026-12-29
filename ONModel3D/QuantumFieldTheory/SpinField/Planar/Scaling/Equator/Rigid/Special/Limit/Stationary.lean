module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Quiet.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Radial.Point.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Cost
import Mathlib.Tactic.Linarith

/-! If every fixed time translate is quiet, compare the entire
bounded response window to its left endpoint. The endpoint does not
depend on which time in the window carries the reading. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special

open Critical Critical.Interaction NonGaussian Filter MeasureTheory Stress.Fixed
open Selection Selection.Observation Selection.Observation.Estimate
open Discrete (Raw signal signal_nonneg)
open Speed (spacing error exponential)
open Peak.Wall (Template Table terminal initial)
open scoped Topology

variable {V : ℝ → Raw} {T : Template (signal V)} {α κ ξ t₀ K : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}

variable {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {ρ β : ℝ}

theorem scales (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (hw : Table V T α κ ξ t₀ K) (hρ : 0 < ρ) (hβ : 0 < β)
    (hspeed : ∀ i : Separate.Test, Speed.Bound (exponential (signal V) t₀ ρ) β
      (measurement ν S p i ∘ spacing)) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (hl : Tendsto (law ν S (probeUnit ν S p) ∘ spacing ∘ t) atTop (𝓝 Q))
    (hv : ∀ u : ℝ, Tendsto (fun i => signal V (t i+u)) atTop (𝓝 0)) :
    Scales Q (-Observation.rate Q p) := by
  by_contra hn
  obtain ⟨ε,he,R,_,hwin⟩ := Ward.Radial.window_of_nonstationary hν hS hp hQ hρ hβ
    (fun t _ => signal_nonneg V t) hw.cap hspeed hn
  obtain ⟨C,hC,hb⟩ := Quiet.block hw (2*R)
  have hs := tendsto_atTop_add_const_right atTop (-R) ht
  have hd : Tendsto (fun i => error (ξ/2) (t i + -R)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_rpow_atTop (half_pos hw.power)).comp hs)
  have hu := ((hv (-R)).add hd).const_mul C
  rw [add_zero,mul_zero] at hu
  obtain ⟨b,hb'⟩ := eventually_atTop.1 hb
  obtain ⟨i,hi,h₀,hb₀,hu₀⟩ := ((hwin t ht hl).and
    ((hs.eventually_ge_atTop 0).and ((hs.eventually_ge_atTop b).and
      (hu.eventually (gt_mem_nhds he))))).exists
  obtain ⟨s,_,hs',ha⟩ := hi
  have hc := (abs_lt.mp hs').1
  have h₁ : t i + -R ≤ s := by linarith
  have h₂ : s - (t i + -R) ≤ 2*R := by linarith only [(abs_lt.mp hs').2]
  have he' := Speed.error_antitone (half_pos hw.power) h₀ (h₀.trans h₁) h₁
  exact ha.not_ge ((hb' s (hb₀.trans h₁) _ h₁ h₂).trans
    ((mul_le_mul_of_nonneg_left (add_le_add le_rfl he') hC.le).trans hu₀.le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special
