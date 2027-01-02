module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Tangent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm.Stage
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The degree one higher uniform estimate bounds the derivative along a unit vector. The sampling operator is used once for the entire graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph

open Filter Finset Real WordJet PowerSeries Network
open Meet (PositiveScale depth window Refines)
open Meet.Weight (Room)
open scoped Classical Topology

variable {X κ : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {p q : X → Direction} {F : Flow.Frame κ}
    {x y : X} {i k j : ℕ} {L M H C : ℝ}
    {w P : ℕ → ℝ} {N : ℕ → ℕ} {l : Filter ℕ}
    {R : ℕ → F.Tone → ℝ} {a : Arm.Rate}
    {G : ℕ → ℕ → F.Tone → X → Direction}

def pick (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  (continuousMultilinearCurryFin1 ℝ X ℝ).toContinuousLinearEquiv.toContinuousLinearMap

def fee (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (i : ℕ) :=
  ‖pick X‖ * (Fintype.card {a : Finset (Fin (1+i)) // a.card = i} *
    ‖(Arm.sample X (1+i)).restore‖)

theorem fee_nonneg (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (i : ℕ) : 0 ≤ fee X i := by unfold fee; positivity

theorem derivative_norm (hM : 0 ≤ M)
    (h : ∀ z : X, ‖z‖ ≤ 1 → |coeff (i+1) (p z)| ≤ M) :
    ‖(Arm.represent p).derivSeries i‖ ≤ fee X i * M := by
  have hh := Arm.represent_bound (k := i+1) hM h
  rw [Nat.add_comm i 1] at hh
  let S := {a : Finset (Fin (1+i)) // a.card = i}
  let Q := Arm.represent p
  have hb : ‖Q.changeOriginSeries 1 i‖ ≤
      (Fintype.card S:ℝ)*(‖(Arm.sample X (1+i)).restore‖*M) := by
    refine (norm_sum_le (univ : Finset S) (fun a =>
      Q.changeOriginSeriesTerm 1 i a a.property)).trans ?_
    refine (sum_le_sum (g := fun _ => ‖(Arm.sample X (1+i)).restore‖*M)
      (fun (a : S) _ => (Q.norm_changeOriginSeriesTerm 1 i a a.property).le.trans hh)).trans_eq ?_
    rw [sum_const,card_univ,nsmul_eq_mul]
  have hc := (pick X).norm_compContinuousMultilinearMap_le (Q.changeOriginSeries 1 i)
  exact (hc.trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))).trans_eq
    (by unfold fee S; ring)

theorem directional (hp : Arm.Graded p) (hq : Arm.Graded q)
    (hM : 0 ≤ M) (h : ∀ z : X, ‖z‖ ≤ 1 → |coeff (i+1) (p z) - coeff (i+1) (q z)| ≤ M)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    |fderiv ℝ (fun z => coeff (i+1) (p z)) x y -
      fderiv ℝ (fun z => coeff (i+1) (q z)) x y| ≤ fee X i*M := by
  have hh := tangent_add (hp.sub hq) hq x y
  simp only [sub_add_cancel] at hh
  rw [← tangent_coeff,← tangent_coeff,hh,map_add,add_sub_cancel_right,
    tangent_rep (hp.sub hq),← Real.norm_eq_abs]
  let Q := (Arm.represent (fun z => p z - q z)).derivSeries i
  have hu : ‖Q‖ ≤ fee X i*M :=
    derivative_norm hM (fun z hz => by rw [map_sub]; exact h z hz)
  refine ((Q (fun _ => x)).le_opNorm y).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hy).trans ?_)
  exact (Q.le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _) (by
    rw [prod_const,card_univ,Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg _) hx)).trans hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph
end
