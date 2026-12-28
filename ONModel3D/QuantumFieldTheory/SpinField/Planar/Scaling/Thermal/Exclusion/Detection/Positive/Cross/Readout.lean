module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Signal

/-! Mixed limits at a fixed physical separation. The two orientations
give zero separately for distinct nonzero charges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical InnerProductSpace Topology
open Selection.Threshold (Fiber)
open Wall (Pair vacuum)
open Axial (far shifted)
open Delete

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {P : Fiber} {χ γ : P.Charge}
  {C : ℕ → Frame P l} {K J : Family N Axial.width} {m : ℕ}
  {U V : ℕ × ι → Pair} {d e : ℝ}

theorem Grounded.pairing (hk : Grounded C χ K) (hj : Grounded C γ J) (m : ℕ) :
    Tendsto (fun z => ⟪signal (P.bottom χ) K m z,signal (P.bottom γ) J m z⟫_ℝ)
      (atTop.curry l) (𝓝 ⟪P.ground χ,P.ground γ⟫_ℝ) := by
  have ht : Tendsto (fun z : ℕ × ι => ⟪(C m).test γ z.2,(C m).test χ z.2⟫_ℝ)
      (atTop.curry l) (𝓝 ⟪P.ground γ,P.ground χ⟫_ℝ) :=
    ((C m).pairing γ χ).comp (tendsto_snd.mono_left curry_le_prod)
  have hu : Tendsto (fun z : ℕ × ι => ‖(C m).test χ z.2‖) (atTop.curry l) (𝓝 1) :=
    ((C m).unit χ).comp (tendsto_snd.mono_left curry_le_prod)
  have hv := inner_move ht (hj m) hu
  rw [real_inner_comm (P.ground χ) (P.ground γ)] at hv
  exact inner_move (hv.congr fun _ => real_inner_comm ..) (hk m) (hj.norm m)

def Readout (l : Filter ι) (N : ι → ℕ) (d : ℝ) (K : Family N Axial.width)
    (m : ℕ) (U : ℕ × ι → Pair) : Prop :=
  ∀ᶠ z in atTop.curry l,
    (∀ σ, (U z).X σ = Axial.width z.1 ^ (-d) * sample K z.1 z.2 σ) ∧
    (∀ σ, (U z).Y σ = far m ^ (2*d) * shifted N K d (far m) z.1 z.2 σ)

theorem readout {Q : ℝ × ℕ × ι → Pair}
    (hx : Represents l atTop Axial.width d (sample K) Q)
    (hy : Exterior.Represents l atTop (shifted N K d) d Q) :
    ∀ᶠ m in atTop, Readout l N d K m (fun z => Q (far m,z)) := by
  filter_upwards [Axial.far_limit.eventually (eventually_curry_iff.mp hx),
    Axial.far_limit.eventually (eventually_curry_iff.mp hy)] with m hm hm'
  exact hm.and hm'

set_option maxHeartbeats 500000 in
theorem Readout.product (hu : Readout l N d K m U) (hv : Readout l N e J m V)
    (hn : Tendsto N l atTop) :
    ∀ᶠ z in atTop.curry l,
      (∫ σ, (U z).X σ * (V z).Y σ ∂vacuum) =
        far m ^ (e-d) * ⟪signal d K m z,signal e J m z⟫_ℝ := by
  refine eventually_curry_iff.mpr ?_
  filter_upwards [eventually_curry_iff.mp hu,eventually_curry_iff.mp hv,
    Axial.width_limit.eventually_le_const (by norm_num : (0:ℝ) < 1/4)] with j hj hj' hsmall
  filter_upwards [hj,hj',(size_large (Axial.width_pos j) hn).eventually_ge_atTop 1,
    hn.eventually_ge_atTop 4] with i hi hi' hh hlarge
  have hs := Axial.small hsmall hlarge m
  have hp : 1 ≤ 2^m * N i := hh.trans hs.le
  rw [factor (m := m) (j := j) (k := j) (K := K) (J := J) (d := d) (e := e)
    hh hh hs hi.1 hi'.2]
  simp only [signal,real_inner_smul_left,real_inner_smul_right,sample,mixed hp,mul_assoc]
  rw [mul_left_comm (weight d m j)]

theorem Readout.limit (hu : Readout l N (P.bottom χ) K m U)
    (hv : Readout l N (P.bottom γ) J m V) (hn : Tendsto N l atTop)
    (hk : Grounded C χ K) (hj : Grounded C γ J) :
    Tendsto (fun z => ∫ σ, (U z).X σ * (V z).Y σ ∂vacuum) (atTop.curry l)
      (𝓝 (far m ^ (P.bottom γ-P.bottom χ) * ⟪P.ground χ,P.ground γ⟫_ℝ)) :=
  ((hk.pairing hj m).const_mul _).congr' ((hu.product hv hn).mono fun _ h => h.symm)

theorem Readout.zero (hu : Readout l N (P.bottom χ) K m U)
    (hv : Readout l N (P.bottom γ) J m V) (hn : Tendsto N l atTop)
    (hk : Grounded C χ K) (hj : Grounded C γ J) (h : χ ≠ γ) :
    Tendsto (fun z => ∫ σ, (U z).X σ * (V z).Y σ ∂vacuum) (atTop.curry l) (𝓝 0) := by
  have ht := hu.limit hv hn hk hj
  rwa [← P.pairing γ,P.other χ γ h,inner_zero_left,mul_zero] at ht

theorem Readout.both (hu : Readout l N (P.bottom χ) K m U)
    (hv : Readout l N (P.bottom γ) J m V) (hn : Tendsto N l atTop)
    (hk : Grounded C χ K) (hj : Grounded C γ J) (h : χ ≠ γ) :
    Tendsto (fun z => ∫ σ, (U z).X σ * (V z).Y σ ∂vacuum) (atTop.curry l) (𝓝 0) ∧
    Tendsto (fun z => ∫ σ, (V z).X σ * (U z).Y σ ∂vacuum) (atTop.curry l) (𝓝 0) :=
  ⟨hu.zero hv hn hk hj h,hv.zero hu hn hj hk h.symm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross
end
