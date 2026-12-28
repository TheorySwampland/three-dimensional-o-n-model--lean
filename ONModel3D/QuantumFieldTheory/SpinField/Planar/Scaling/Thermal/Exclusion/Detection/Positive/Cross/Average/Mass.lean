module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Average.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Signed.Pair

/-! The quarter average preserves the limiting normalization and
both crossings against the target. This only requires invariance of
the target's ground vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Average

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical InnerProductSpace Topology
open Wall (Pair vacuum)
open Mixing (average averaged)
open Selection.Threshold (Fiber)
open Axial (far)
open Signed (Realization)

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {m : ℕ} {P : Fiber}
  {C : ℕ → Frame P l} {K J : Positive.Family N Axial.width} {χ γ ψ : P.Charge}
  {U V : ℕ × ι → Pair}

theorem zero (hu : Readout l N (P.bottom χ) K m U) (hv : Readout l N (P.bottom γ) J m V)
    (hn : Tendsto N l atTop) (hk : Grounded C χ K) (hj : Grounded C γ J)
    (h : Fixed (C m) χ ∨ Fixed (C m) γ) (hne : χ ≠ γ) :
    Tendsto (fun z => ∫ σ, (averaged (U z)).X σ * (averaged (V z)).Y σ ∂vacuum)
      (atTop.curry l) (𝓝 0) := by
  have ht := limit hu hv hn hk hj h
  rwa [← P.pairing γ,P.other χ γ hne,inner_zero_left,mul_zero] at ht

theorem unit (hu : Readout l N (P.bottom χ) K m U)
    (hn : Tendsto N l atTop) (hk : Grounded C χ K) (h : Fixed (C m) χ) :
    Tendsto (fun z => (source (averaged (U z))).real Set.univ)
      (atTop.curry l) (𝓝 1) := by
  have ht := limit hu hu hn hk hk (.inl h)
  rw [sub_self,Real.rpow_zero,one_mul,real_inner_self_eq_norm_sq,P.unit,one_pow] at ht
  exact ht.congr fun z => (Detection.total (averaged (U z))).symm

variable {F : ℝ → Frame P l} {R : Requirement P l N}

def Invariant (F : ℝ → Frame P l) (χ : P.Charge) : Prop :=
  ∀ᶠ m : ℕ in atTop, Fixed (F ((2:ℝ)^m)) χ

theorem mass (Y : Realization F χ ψ R) (hn : Tendsto N l atTop) (h : Invariant F χ) :
    Tendsto (fun z : ℕ × ℕ × ι => (source (averaged (Y.Q (far z.1,z.2)))).real Set.univ)
      (atTop.curry (atTop.curry l)) (𝓝 1) := by
  refine nested (g := fun _ => 1) tendsto_const_nhds ?_
  filter_upwards [readout Y.inner Y.outer,h] with m hm hi
  exact unit hm hn (Y.retained.grounded hn Y.point) hi

theorem mean (X : Wall.Observable) :
    (∫ σ, average X σ ∂vacuum) = ∫ σ, X σ ∂vacuum := by
  rw [← Mixing.orbit_eq]
  exact Mixing.integral_orbit (.of_continuous X.continuous)

theorem average_one : average 1 = 1 := by
  ext σ
  rw [← Mixing.orbit_eq,Mixing.orbit_apply]
  norm_num

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Average
end
