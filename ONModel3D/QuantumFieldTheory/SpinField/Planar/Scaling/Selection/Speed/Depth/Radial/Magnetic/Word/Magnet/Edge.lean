module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Increment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Posterior.Definition

/-! Translate the first lattice difference of a spin to any point in the inner box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet

open Critical MeasureTheory NonGaussian
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.WallGate.Door (predict predict_depends predict_continuous)
open Equator.Window.Ramp.Budget.Plan.Scale (State leg leg_pos Growth)
open Selection.Observation.Estimate
open Magnetic.Word.Cube (Good)
open scoped Classical Topology
variable {ν : State} {M C B α b K U : ℝ} {r N s l d k : ℕ} {X Y : Observable}

open Displacement (step step_mem add_mem)
open QFTInfra.LatticeMaximalCorrelation (incr shift)
open Filter
variable {i : Fin 2} {x y : Site}

open Thermal.Heated.Insertion.Moment (translated_prediction)
open Thermal.Exclusion.Wall.Prediction (pin Pin)
open Thermal.Detect.Displacement.Posterior (Costs)
open Thermal.Dose.Transport (magnet)

theorem edge_local (hx : x ∈ box r) (hr : 1 ≤ r) (i : Fin 2) (j : Fin 3) :
    Displacement.Posterior.Local (2*r) (spinAt (x + Displacement.step j) i - spinAt x i) := by
  have h₁ := Critical.Cut.box_subset (show r+1 ≤ 2*r by omega) (add_mem hx (step_mem j))
  have h₂ := Critical.Cut.box_subset (show r ≤ 2*r by omega) hx
  refine ⟨(coordinate_bounded _ i).sub (coordinate_bounded _ i),?_⟩
  intro σ τ h
  rw [Pi.sub_apply,Pi.sub_apply,spinAt_local h₁ i h,spinAt_local h₂ i h]

theorem edge {A H : ℝ} (h : Costs betaChi d B A) (hr : d ≤ r)
    (hx : x ∈ box r) (hN : 2*r ≤ N) (hH : 0 < H) (hp : Pin H)
    (i : Fin 2) (j : Fin 3) :
    prediction (spinAt (x + Displacement.step j) i - spinAt x i) N ≤
      H * (B * prediction (incr (Displacement.step j) (Single.spin i)) r) := by
  have hr' : 1 ≤ r := (by decide : 1 ≤ 2).trans (h.lower.trans hr)
  have ht := edge_local hx hr' i j
  refine (Single.prediction_compare hH hp (by omega) hN ht.bounded ht.depends).trans
    (mul_le_mul_of_nonneg_left ?_ hH.le)
  have hb : Displacement.Posterior.Local r (incr (Displacement.step j) (Single.spin i)) := by
    have hh := Critical.Cut.box_subset hr' (step_mem j)
    have he := forward 0 j i
    rw [zero_add,QFTInfra.LatticeMaximalCorrelation.shift_zero] at he
    rw [← he]
    refine ⟨(coordinate_bounded _ i).sub (coordinate_bounded _ i),?_⟩
    intro σ τ h
    rw [Pi.sub_apply,Pi.sub_apply,spinAt_local hh i h,spinAt_local (WallGate.origin_mem r) i h]
  rw [prediction_wall ht.bounded.1,prediction_wall hb.bounded.1,forward]
  let : Thermal.Detect.Coupling betaChi := ⟨Threshold.betaChi_pos,le_rfl⟩
  exact translated_prediction h hr hx hb

theorem gradients (a : Growth ν α C) (ht : Current.BoundedTwist) :
    ∃ B > (0:ℝ), ∀ᶠ N : ℕ in atTop, ∀ x ∈ box (N/2), ∀ i j,
      prediction (spinAt (x + Displacement.step j) i - spinAt x i) N ≤ B * leg ν N / N := by
  obtain ⟨H,hH,hp⟩ := pin ht
  obtain ⟨d,M,A,hc⟩ := Thermal.Detect.Displacement.Posterior.costs ht
  have hc' := hc betaChi ⟨Threshold.betaChi_pos,le_rfl⟩
  obtain ⟨K,hK,h⟩ := Discrete.Cover.Increment.order a.free (show 0 < 1 by decide)
  have hM := hc'.pos
  have hC := a.constant_pos
  refine ⟨H*M*K*Real.sqrt C*(C*3)*3,by positivity,?_⟩
  have hf : Tendsto (fun N : ℕ => N/2) atTop atTop :=
    tendsto_atTop.2 fun k => (eventually_ge_atTop (2*k)).mono fun n hn => by omega
  filter_upwards [hf.eventually h,hf.eventually_ge_atTop d] with N hn hr x hx i j
  have hr' : 1 ≤ N/2 := by have := hc'.lower; change d ≤ N/2 at hr; omega
  have hl : (N:ℝ) ≤ 3*((N/2:ℕ):ℝ) := by exact_mod_cast (by omega : N ≤ 3*(N/2))
  have h₀ : 0 < ((N/2:ℕ):ℝ) := Nat.cast_pos.mpr hr'
  have h₁ : 0 < (N:ℝ) := Nat.cast_pos.mpr (by omega)
  have h₂ := leg_pos a.free N
  have hu := Single.leg_le a hr' (show N/2 ≤ N by omega)
  have hv := hu.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((div_le_iff₀ h₀).mpr hl) hC.le) h₂.le)
  have hi : prediction (incr (Displacement.step j) (Single.spin i)) (N/2) ≤ K * magnet ν (N/2) / (N/2:ℕ) := by
    simpa only [Displacement.differences,pow_one] using! hn i [j] rfl
  refine (edge hc' hr hx (by omega) hH hp i j).trans ?_
  have h₃ := (Single.magnet_le_leg a hr').trans (mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg C))
  have h₄ := hi.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₃ hK.le) h₀.le)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₄ hM.le) hH.le).trans ?_
  rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ h₀ h₁]
  exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet
end
