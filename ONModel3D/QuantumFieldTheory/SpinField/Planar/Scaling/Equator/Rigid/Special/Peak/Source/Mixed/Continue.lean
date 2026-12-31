module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Dilate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Symmetry
import NonzeroQFT.AngularVolume
import UniqueCFT.Field.AnalyticGeometry
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.FinCases

/-! Remove the packet geometry by common translations and analytic
continuation. Each physical dilation is fixed before continuing
the two functions of the insertion positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed

open Filter MeasureTheory NonGaussian Real Set
open Critical Stress.Fixed
open QFTInfra.Foundation (Point Config)
open Insertion (axisPoint)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (ae_injective_config)
open scoped Topology

variable {m : ℕ} {a ρ r C : ℝ}

def packetOrigin (a : ℝ) (x : Config 2 (m+1)) := x 0 - axisPoint (2*a)

def decode (a : ℝ) (x : Config 2 (m+1)) (i : Fin m) : Point 2 :=
  let y := x i.succ - packetOrigin a x
  ![a - y 2, y 1, y 0]

theorem recovery (a : ℝ) (x : Config 2 (m+1)) :
    (fun j => packetOrigin a x + packet a (decode a x) j) = x := by
  funext j
  cases j using Fin.cases with
  | zero => simp [packetOrigin, packet]
  | succ i =>
    funext k
    fin_cases k <;> simp [packet, opposite, decode]

theorem decoded (a : ℝ) (z : Config 2 m) : decode a (packet a z) = z := by
  funext i j
  fin_cases j <;> simp [decode, packetOrigin, packet, opposite]

theorem sector_open (a ρ : ℝ) (m : ℕ) :
    IsOpen {x : Config 2 (m+1) | ∀ i, decode a x i ∈ Metric.ball 0 ρ} := by
  simp only [ofPred_forall]
  refine isOpen_iInter_of_finite fun i => Metric.isOpen_ball.preimage ?_
  refine continuous_pi fun j => ?_
  fin_cases j <;> simp only [decode, packetOrigin, Pi.sub_apply] <;> fun_prop

variable {u : Ultrafilter ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {X : ℕ → Observable} (A : Table u ν t X)
    (ht : Tendsto t u atTop) (hν : IsFreeBoundaryState betaChi ν) (hx : Scalar u t X)

include ht hν hx

theorem Table.continue_scale (hr : 0 < r) (hρ : 0 < ρ) (k : Fin m → Fin 2)
    (h : ∀ z : Config 2 m, Function.Injective (packet a z) → (∀ i, z i ∈ Metric.ball 0 ρ) →
      A.H _ (fields k) (packet a z) = C * A.H _ (fields k) (r • packet a z))
    {z : Config 2 (m+1)} (hz : Function.Injective z) :
    A.H _ (fields k) z = C * A.H _ (fields k) (r • z) := by
  let K := {x : Config 2 (m+1) | Function.Injective x}
  let D : Config 2 (m+1) →L[ℝ] Config 2 (m+1) := r • ContinuousLinearMap.id ℝ _
  have hs {x : Config 2 (m+1)} (hi : Function.Injective x) :
      Function.Injective (r • x) := (smul_right_injective (Point 2) hr.ne').comp hi
  have hu : AnalyticOnNhd ℝ (A.H _ (fields k)) K := fun _ hi => (A.read _).analytic hi
  have hv : AnalyticOnNhd ℝ (fun x => C * A.H _ (fields k) (r • x)) K :=
    fun x hi => analyticAt_const.mul (((A.read _).analytic (hs hi)).comp (D.analyticAt x))
  have ho := sector_open a ρ m
  have he : ∀ i, decode a (packet (m := m) a 0) i ∈ Metric.ball 0 ρ := by
    rw [decoded]
    exact fun _ => Metric.mem_ball_self hρ
  obtain ⟨y,hy,hy'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (ho.measure_pos volume ⟨_,he⟩).ne' (ae_restrict_of_ae (ae_injective_config (m+1)))
  refine hu.eqOn_of_preconnected_of_eventuallyEq hv
    (UniqueCFT.isPreconnected_distinct_config _) hy' ?_ hz
  filter_upwards [ho.eventually_mem hy, (UniqueCFT.isOpen_distinct_config _).eventually_mem hy']
    with x h₁ h₂
  let y := packet a (decode a x)
  have eq : (fun i => packetOrigin a x + y i) = x := recovery a x
  have hi : Function.Injective y := by
    have hh : Function.Injective (fun i => packetOrigin a x + y i) := by rwa [eq]
    exact fun _ _ h => hh (congrArg (packetOrigin a x + ·) h)
  have hd : (fun i => r • packetOrigin a x + (r • y) i) = r • x := by
    funext i
    exact (smul_add r (packetOrigin a x) (y i)).symm.trans (congrArg (r • ·) (congrFun eq i))
  have hl := A.translate ht hν hx (fields k) hi (packetOrigin a x)
  have hl' := A.translate ht hν hx (fields k) (hs hi) (r • packetOrigin a x)
  rw [eq] at hl
  rw [hd] at hl'
  exact hl.trans ((h _ hi h₁).trans (congrArg (C * ·) hl'.symm))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed
end
