module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Energy.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Step.Markov
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Dynamics

/-! # The positive-time flow of the critical lattice plane

A transfer step advances by two lattice levels. At inverse spacing
exp(t), its physical duration is therefore 2 / exp(t). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane

open Filter MeasureTheory
open scoped Topology InnerProductSpace
open StatisticalMechanics UniqueCFT.Entropy
open Equator.Plane (Bit data block layer sample block_mono)
open Equator.Plane.Bridge (Row Config)
open NonGaussian (betaChi)

variable {ν : ProbabilityMeasure Config}
open Ultra Complex

variable {U : Ultrafilter ℕ} {V : Ultrafilter Index} {t : ℕ → ℝ}

def speed (t : ℕ → ℝ) (p : Index) := Real.exp (t p.1) / 2

theorem speed_pos (t : ℕ → ℝ) (p : Index) : 0 < speed t p :=
  half_pos (Real.exp_pos _)

theorem speed_limit (hv : (V : Filter Index) ≤ mesh U) (ht : Tendsto t U atTop) :
    Tendsto (speed t) V atTop := by
  have hf : Tendsto (fun p : Index => p.1) V U := by
    rw [tendsto_def]
    intro s hs
    exact (eventually_mesh.mpr ((show ∀ᶠ i in U, i ∈ s from hs).mono
      (fun _ hi => .of_forall fun _ => .of_forall fun _ => hi))).filter_mono hv
  exact (Real.tendsto_exp_atTop.comp (ht.comp hf)).atTop_div_const zero_lt_two

def count (t : ℕ → ℝ) (s : ℝ) (i : ℕ) :=
  Energy.ticks (Real.exp (t i) / 2) s

variable (hν : IsFreeBoundaryState betaChi ν)

def clock (t : ℕ → ℝ) : Flow Wave.Layer :=
  Energy.motion (transfer (step hν)) (fun p => transfer_positive _ p (step_positive hν))
    (fun p => (transfer_norm _ p).trans (step_norm hν)) (speed_pos t)

theorem clock_power (hv : (V : Filter Index) ≤ mesh U) (ht : Tendsto t U atTop)
    {s : ℝ} (hs : 0 < s) :
    (clock hν t).evolution V (s*I) =
      operator V (layerPower (step hν) (step_norm hν) (count t s)) := by
  unfold clock
  refine Energy.motion_power _ _ _ _ (speed_limit hv ht) hs ?_
  exact fun _ => rfl

theorem clock_embed (hv : (V : Filter Index) ≤ mesh U) (ht : Tendsto t U atTop)
    {s : ℝ} (hs : 0 < s) (x : Ultra.Space U (family ν)) :
    (clock hν t).evolution V (s*I) (embed hν hv x) =
      embed hν hv (operator U (wholePower (step hν) (step_norm hν) (count t s)) x) := by
  rw [clock_power hν hv ht hs]
  exact power_embed hν hv _ _ x

theorem level (x : Whole ν) (m : ℕ) :
    (step hν ^ m) x =
      (lpMeas ℂ ℂ Recovery.Plane.face 2 ν.toMeasure).orthogonalProjectionOnto
        (timeTranslate hν ((2*m : ℕ) : ℤ) x.val) := by
  rw [step,← sq,← pow_mul]
  exact forward_pow hν _ x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane
end
