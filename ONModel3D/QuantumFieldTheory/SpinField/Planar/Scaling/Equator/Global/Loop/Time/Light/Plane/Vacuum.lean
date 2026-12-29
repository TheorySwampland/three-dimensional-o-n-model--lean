module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Clock
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Stationary

/-! # The actual finite-box vacuum on the physical clock

The finite comparison need not preserve the vacuum exactly. The
whole-plane intertwiner at positive heat time determines its limit. -/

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
    (hν : IsFreeBoundaryState betaChi ν)

theorem step_power_vacuum (m : ℕ) (i : ℕ) :
    (step hν ^ m) ((vacuum ν).val i) = (vacuum ν).val i := by
  induction m with
  | zero => rw [pow_zero]; rfl
  | succ m ih =>
    rw [pow_succ',mul_apply_eq_comp,ih]
    exact step_vacuum hν

theorem wholePower_vacuum (U : Ultrafilter ℕ) (m : ℕ → ℕ) :
    operator U (wholePower (step hν) (step_norm hν) m) (vector U (vacuum ν)) =
      vector U (vacuum ν) := by
  rw [operator_vector]
  apply vector_eq
  exact .of_forall fun i => step_power_vacuum hν (m i) i

variable (hv : (V : Filter Index) ≤ mesh U) (ht : Tendsto t U atTop)

include hv ht in
theorem heat_vacuum :
    (clock hν t).evolution V I (vector V Wave.state) = vector V Wave.state := by
  have h1 := clock_embed hν hv ht zero_lt_one (vector U (vacuum ν))
  rwa [ofReal_one,one_mul,wholePower_vacuum,embed_vacuum] at h1

include hv ht in
theorem clock_vacuum {z : ℂ} (hz : 0 ≤ z.im) :
    (clock hν t).evolution V z (vector V Wave.state) = vector V Wave.state :=
  (clock hν t).stationary V (Wave.norm_state V) (heat_vacuum hν hv ht) hz

include hv ht in
theorem vacuum_mem : vector V Wave.state ∈ (clock hν t).regular V := by
  rw [← heat_vacuum hν hv ht]
  exact (clock hν t).evolution_mem V (by simp) _

def ground (hv : (V : Filter Index) ≤ mesh U) (ht : Tendsto t U atTop) :
    (clock hν t).regular V :=
  ⟨vector V Wave.state,vacuum_mem hν hv ht⟩

theorem ground_norm : ‖ground hν hv ht‖ = 1 := Wave.norm_state V

theorem ground_fixed {z : ℂ} (hz : 0 ≤ z.im) :
    (clock hν t).dynamics V z (ground hν hv ht) = ground hν hv ht := by
  apply Subtype.ext
  rw [Flow.dynamics_apply _ _ hz]
  exact clock_vacuum hν hv ht hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane
end
