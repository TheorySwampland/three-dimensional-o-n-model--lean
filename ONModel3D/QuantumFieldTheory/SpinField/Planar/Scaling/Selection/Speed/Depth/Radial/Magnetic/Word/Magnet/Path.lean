module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet.Linear
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Path

/-! Telescope a single displaced spin along a path inside its own small box. -/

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

def spinAt (x : Site) (i : Fin 2) : Observable := fun σ => (σ x).val i

theorem continuous_spinAt (x : Site) (i : Fin 2) : Continuous (spinAt x i) :=
  (EuclideanSpace.proj i).continuous.comp (continuous_apply x).subtypeVal

theorem spinAt_local (hx : x ∈ box r) (i : Fin 2) :
    DependsOn (spinAt x i) (box r : Set Site) :=
  fun _ _ h => congrArg (fun z : Spin 2 => z.val i) (h x hx)

theorem spinAt_shift (x : Site) (i : Fin 2) :
    spinAt x i = QFTInfra.LatticeMaximalCorrelation.shift x (Single.spin i) := by
  funext σ
  simp [spinAt,Single.spin,QFTInfra.LatticeMaximalCorrelation.shift,
    QFTInfra.LatticeMaximalCorrelation.translate]

theorem forward (x : Site) (j : Fin 3) (i : Fin 2) :
    spinAt (x + Displacement.step j) i - spinAt x i =
      QFTInfra.LatticeMaximalCorrelation.shift x (incr (Displacement.step j) (Single.spin i)) := by
  funext σ
  simp [spinAt,Single.spin,QFTInfra.LatticeMaximalCorrelation.shift,incr,
    QFTInfra.LatticeMaximalCorrelation.translate]

theorem symm (X Y : Observable) (N : ℕ) :
    prediction (X - Y) N = prediction (Y - X) N := by
  rw [show X-Y = (-1:ℝ) • (Y-X) by simp,prediction_smul,abs_neg,abs_one,one_mul]

set_option maxHeartbeats 650000 in
theorem path (hx : x ∈ box r) (hb : 0 ≤ B) (h : ∀ y ∈ box r, ∀ j,
    prediction (spinAt (y + Displacement.step j) i - spinAt y i) N ≤ B) :
    prediction (spinAt x i - Single.spin i) N ≤ 3*r*B := by
  have aux (u : Site) (hu : u ∈ box r) :
      prediction (spinAt u i - Single.spin i) N ≤ (Displacement.steps u : ℝ)*B := by
    induction u using WellFounded.induction (measure Displacement.steps).wf with
    | h u ih =>
      by_cases h0 : u = 0
      · rw [h0,show spinAt 0 i = Single.spin i from rfl,sub_self,
          ← zero_smul ℝ (Single.spin i),prediction_smul,abs_zero,zero_mul]
        exact mul_nonneg (Nat.cast_nonneg _) hb
      obtain ⟨v,hv,hstep,j,hj⟩ := Displacement.before hu h0
      have hm : prediction (spinAt u i - spinAt v i) N ≤ B := by
        rcases hj with h₁|h₁
        · rw [← h₁]
          exact h _ hv j
        rw [symm,← h₁]
        exact h _ hu j
      have hlt : Displacement.steps v < Displacement.steps u := by omega
      have hi (z) := coordinate_bounded z i
      rw [← hstep,Nat.cast_succ,add_mul,one_mul,add_comm,
        show spinAt u i - Single.spin i = (spinAt u i - spinAt v i) +
          (spinAt v i - Single.spin i) by abel]
      exact (prediction_add_le ((hi u).sub (hi v)) ((hi v).sub (hi 0)) N).trans
        (add_le_add hm (ih v hlt hv))
  exact (aux x hx).trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast Displacement.steps_le hx) hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet
end
