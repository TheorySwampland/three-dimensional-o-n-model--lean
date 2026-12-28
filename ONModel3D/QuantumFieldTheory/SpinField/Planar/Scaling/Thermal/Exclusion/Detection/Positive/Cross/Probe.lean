module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Adjoint

/-! Test a signed insertion against its own ground state. The corresponding
positive finite-rank insertion has the same weak limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical InnerProductSpace Topology
open Selection.Threshold (Fiber)
open Mixing (Resolution)

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {P : Fiber} {χ ψ : P.Charge}
  {D : P.E →L[ℝ] P.E} {x : Resolution P} {C : ℕ → Frame P l}

def terminal (χ : P.Charge) (D : P.E →L[ℝ] P.E) :=
  (2:ℝ)^(P.bottom χ) • D (P.ground χ)

theorem terminal_unit (h : (2:ℝ)^(P.bottom χ) * ‖D (P.ground χ)‖ = 1) :
    ‖terminal χ D‖ = 1 := by
  rw [terminal,norm_smul,Real.norm_of_nonneg (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _).le,h]

/-- One scalar reading per signed leg, before selecting a positive kernel. -/
structure Reads (C : ℕ → Frame P l) (χ : P.Charge) (x : Resolution P) (D : P.E →L[ℝ] P.E)
    (j : ℕ) (b : Board l N (Axial.width j)) : Prop where
  isometry : ∀ᶠ i in l, Isometry (image (b.rep i))
  weak : ∀ m : ℕ, 3 ≤ m+j →
    Tendsto (fun i => ⟪vector b b.signed i (2^m * N i),(C m).test χ i⟫_ℝ) l
      (𝓝 ⟪D (x.state (m+j)),terminal χ D⟫_ℝ)

/-- The positive kernel limit uses exactly the same terminal test. -/
def Measures (C : ℕ → Frame P l) (χ : P.Charge) (x : Resolution P) (D : P.E →L[ℝ] P.E)
    (j : ℕ) (K : Board.Patch N (Axial.width j)) : Prop :=
  ∀ m : ℕ, 3 ≤ m+j →
    Tendsto (fun i => ⟪wave (2^m * N i) (read _ (K i)),(C m).test χ i⟫_ℝ) l
      (𝓝 ⟪D (x.state (m+j)),terminal χ D⟫_ℝ)

variable {j : ℕ} {b : Board l N (Axial.width j)}
  {K : Board.Patch N (Axial.width j)} {T : ∀ i, Square.Map (size (Axial.width j) (N i))}

theorem Reads.measures (h : Reads C χ x D j b) (hn : Tendsto N l atTop)
    (hk : b.Fitted K T b.signed) : Measures C χ x D j K := by
  intro m hm
  have hp : ∀ᶠ i in l, 1 ≤ 2^m * N i := by
    filter_upwards [hn.eventually_gt_atTop 0] with i hi
    exact Nat.succ_le_iff.mpr (by positivity)
  exact inner_move (h.weak m hm) (fitted hk h.isometry hp) ((C m).unit χ)

theorem Measures.scaled (h : Measures C χ x D j K) {s : ℝ} (hs : 0 ≤ s) :
    Measures C χ (rescale s x) D j (fun i => (K i).scaled hs) := by
  intro m hm
  change Tendsto _ l (𝓝 ⟪D (s • x.state (m+j)),terminal χ D⟫_ℝ)
  rw [map_smul,real_inner_smul_left]
  refine ((h m hm).const_mul s).congr fun i => ?_
  rw [wave_scaled,real_inner_smul_left]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross
end
