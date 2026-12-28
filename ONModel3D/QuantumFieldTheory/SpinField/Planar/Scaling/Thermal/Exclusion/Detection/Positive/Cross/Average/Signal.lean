module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Average.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Invariant
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Projected

/-! Only the chosen charge needs a quarter-turn invariant ground
test. Each mixed pairing places the average on that charge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Average

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical InnerProductSpace Topology
open Wall (Pair Observable vacuum)
open Mixing (spin wave_smul average averaged)
open Selection.Threshold (Fiber)
open Axial (far)

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {m : ℕ} {P : Fiber}
  {C : ℕ → Frame P l} {K J : Family N Axial.width} {χ γ : P.Charge}

def Fixed (C : Frame P l) (χ : P.Charge) : Prop :=
  Tendsto (fun i => dist (spin (C.test χ i)) (C.test χ i)) l (𝓝 0)

private theorem smul (a : ℝ) (X : Observable) : average (a • X) = a • average X :=
  ContinuousMap.ext (Delete.Exterior.average_scale (A := a • X) (B := X) (c := a)
    (fun _ => rfl))

theorem near (hk : Grounded C χ K) (h : Fixed (C m) χ) :
    Tendsto (fun z => dist (projected (P.bottom χ) K m z) (signal (P.bottom χ) K m z))
      (atTop.curry l) (𝓝 0) := by
  let X (z : ℕ × ι) : Observable := weight (P.bottom χ) m z.1 • sample K z.1 z.2
  let p (z : ℕ × ι) := 2^m * N z.2
  let v (z : ℕ × ι) := (C m).test χ z.2
  have hx : Tendsto (fun z => dist (wave (p z) (X z)) (v z)) (atTop.curry l) (𝓝 0) := by
    simp only [X,wave_smul]
    exact hk m
  have hv : Tendsto (fun z => dist (spin (v z)) (v z)) (atTop.curry l) (𝓝 0) :=
    Tendsto.comp h (tendsto_snd.mono_left curry_le_prod)
  simpa only [X,smul,wave_smul,p,projected,signal] using Mixing.average_dist hx hv

theorem left (hk : Grounded C χ K) (hj : Grounded C γ J) (h : Fixed (C m) χ) :
    Tendsto (fun z => ⟪projected (P.bottom χ) K m z,signal (P.bottom γ) J m z⟫_ℝ)
      (atTop.curry l) (𝓝 ⟪P.ground χ,P.ground γ⟫_ℝ) :=
  inner_move (hk.pairing hj m) (near hk h) (hj.norm m)

theorem right (hn : Tendsto N l atTop) (hk : Grounded C χ K)
    (hj : Grounded C γ J) (h : Fixed (C m) γ) :
    Tendsto (fun z => ⟪projected (P.bottom χ) K m z,signal (P.bottom γ) J m z⟫_ℝ)
      (atTop.curry l) (𝓝 ⟪P.ground χ,P.ground γ⟫_ℝ) := by
  rw [real_inner_comm (P.ground γ) (P.ground χ)]
  refine (left hj hk h).congr' (eventually_curry_iff.mpr (.of_forall fun j => ?_))
  filter_upwards [hn.eventually_gt_atTop 0] with i hi
  have hp : 1 ≤ 2^m * N i := Nat.succ_le_iff.mpr (by positivity)
  rw [pairing hp,real_inner_comm]

variable {U V : ℕ × ι → Pair}

theorem limit (hu : Readout l N (P.bottom χ) K m U) (hv : Readout l N (P.bottom γ) J m V)
    (hn : Tendsto N l atTop) (hk : Grounded C χ K) (hj : Grounded C γ J)
    (h : Fixed (C m) χ ∨ Fixed (C m) γ) :
    Tendsto (fun z => ∫ σ, (averaged (U z)).X σ * (averaged (V z)).Y σ ∂vacuum)
      (atTop.curry l) (𝓝 (far m ^ (P.bottom γ-P.bottom χ) * ⟪P.ground χ,P.ground γ⟫_ℝ)) := by
  have ht := h.elim (left hk hj) (right hn hk hj)
  refine (ht.const_mul _).congr' (eventually_curry_iff.mpr ?_)
  filter_upwards [eventually_curry_iff.mp hu,eventually_curry_iff.mp hv] with j hj hj'
  filter_upwards [hj,hj',(size_large (Axial.width_pos j) hn).eventually_ge_atTop 1,
    hn.eventually_gt_atTop 0] with i hi hi' hh hp
  exact (factor (m := m) (j := j) (K := K) (J := J) (d := P.bottom χ) (e := P.bottom γ)
    hh (Nat.succ_le_iff.mpr (by positivity)) hi.1 hi'.2).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Average
end
