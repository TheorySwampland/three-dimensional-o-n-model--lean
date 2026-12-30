module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Slit.Dense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Slit.Time

/-! A bounded reading between two separated preparations can be
tested from either boundary of its slab. Positivity of the opposite
preparation controls all the resulting plane vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Slit

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum predict)
open Cross.Plane (State heat rep value)
open Transfer (plane)
open Rank (Patch element)
open Positive.Opposite (reverse)
open FixedCenter.Large.Projection (lift inner_lift)
open InnerProductSpace (rankOne)
open ContinuousLinearMap (adjoint)
open Stiffness.Markov (upper lower reindex mirror)

variable {h : ℕ} {X Y : Observable}

open Selection.Threshold (Fiber)
open Cone (Realizes Member)
open Positive.Cross (Frame)

variable {ι : Type*} {l : Filter ι} {P : Fiber}
    {A B : Frame P l} {v w R S : ι → State} {x y : P.E}

open CenterPlane (observed)

variable {p q : ℤ} {F : Observable}

def forecast (p : ℤ) (X : Observable) := project0 (atTime (-p) X)

theorem lower_zero (h : DependsOn X (Stiffness.Markov.lower 2 p)) :
    DependsOn (atTime (-p) X) (Stiffness.Markov.lower 2 0) := by
  simpa only [neg_add_cancel] using time_lower (p := -p) h

theorem upper_zero (h : DependsOn X (Stiffness.Markov.upper 2 p)) :
    DependsOn (atTime (-p) X) (Stiffness.Markov.upper 2 0) := by
  simpa only [neg_add_cancel] using time_upper (p := -p) h

private theorem shorter (m : ℕ) (x : State) : ‖(heat^m) x‖ ≤ ‖x‖ := by
  simpa only [map_zero,dist_zero_right] using Positive.heat_le Cross.Plane.contraction x 0 m

theorem later (hx : DependsOn X (Stiffness.Markov.lower 2 p)) (h : p ≤ q) :
    ‖forecast q X‖ ≤ ‖forecast p X‖ := by
  have ht := past (lower_zero hx) (q-p).toNat
  rw [time_add,Int.toNat_of_nonneg (sub_nonneg.mpr h),
    show -(q-p)+ -p = -q by omega] at ht
  rw [forecast,ht]
  exact shorter ..

theorem earlier (hy : DependsOn Y (Stiffness.Markov.upper 2 q)) (h : p ≤ q) :
    ‖forecast p Y‖ ≤ ‖forecast q Y‖ := by
  have ht := future (upper_zero hy) (q-p).toNat
  rw [time_add,Int.toNat_of_nonneg (sub_nonneg.mpr h),
    show q-p+ -q = -p by omega] at ht
  rw [forecast,ht]
  exact shorter ..

theorem dominate (hp : ∀ σ, 0 ≤ X σ) (hf : ∀ σ, |F σ| ≤ 1) (p : ℤ) :
    ‖forecast p (F*X)‖ ≤ ‖forecast p X‖ := by
  let G := atTime (-p) (F*X)
  let H := atTime (-p) X
  have hh : (fun σ => ‖G σ‖) ≤ᵐ[vacuum] ⇑H := by
    refine .of_forall fun σ => ?_
    change ‖F (shift (Pi.single 2 (-p)) σ) * X (shift (Pi.single 2 (-p)) σ)‖ ≤ X (shift (Pi.single 2 (-p)) σ)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hp _)]
    exact mul_le_of_le_one_left (hp _) (hf _)
  have hb := condExp_mono (m := observed 2 (plane 0))
    (Wall.integrable G).norm (Wall.integrable H) hh
  rw [← Cross.Plane.embed.norm_map,← Cross.Plane.embed.norm_map (forecast p X)]
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [(Cross.Plane.agrees _).trans (projected G),
    (Cross.Plane.agrees _).trans (projected H),(norm_condExp_le G).trans hb] with σ h₁ h₂ h
  change ‖Cross.Plane.embed (project0 G) σ‖ ≤ ‖Cross.Plane.embed (project0 H) σ‖
  rw [h₁,h₂]
  exact h.trans (le_abs_self _)

def score (X F Y : Observable) : ℝ := ∫ σ, X σ * F σ * Y σ ∂vacuum

theorem score_comm (X F Y : Observable) : score X F Y = score Y F X :=
  integral_congr_ae (.of_forall fun _ => by dsimp only; ring)

theorem score_left (hx : DependsOn X (Stiffness.Markov.lower 2 p))
    (hy : DependsOn Y (Stiffness.Markov.upper 2 p))
    (hf : DependsOn F (Stiffness.Markov.upper 2 p)) :
    score X F Y = ⟪forecast p X,forecast p (F*Y)⟫_ℝ := by
  have ht : DependsOn (F*Y : Observable) (Stiffness.Markov.upper 2 p) :=
    fun _ _ e => congrArg₂ (· * ·) (hf e) (hy e)
  refine Eq.trans ?_ (ordered (lower_zero hx) (upper_zero ht))
  refine Eq.trans ?_ (shifted_integral (Pi.single 2 (-p)) (X * (F*Y))).symm
  exact integral_congr_ae (.of_forall fun σ => mul_assoc (X σ) (F σ) (Y σ))

theorem score_right (hx : DependsOn X (Stiffness.Markov.lower 2 q))
    (hy : DependsOn Y (Stiffness.Markov.upper 2 q))
    (hf : DependsOn F (Stiffness.Markov.lower 2 q)) :
    score X F Y = ⟪forecast q Y,forecast q (F*X)⟫_ℝ := by
  have ht : DependsOn (F*X : Observable) (Stiffness.Markov.lower 2 q) :=
    fun _ _ e => congrArg₂ (· * ·) (hf e) (hx e)
  rw [real_inner_comm]
  refine Eq.trans ?_ (ordered (lower_zero ht) (upper_zero hy))
  refine Eq.trans ?_ (shifted_integral (Pi.single 2 (-q)) (F * X * Y)).symm
  exact integral_congr_ae (.of_forall fun σ => congrArg (· * Y σ) (mul_comm (X σ) (F σ)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Slit
end
