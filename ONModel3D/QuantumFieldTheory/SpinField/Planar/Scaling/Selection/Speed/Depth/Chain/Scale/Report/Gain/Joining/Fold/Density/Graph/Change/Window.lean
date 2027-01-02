module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Change.Control
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Choose the required precision before the depth multiplier. Both inverse estimates share the physical zeroth-order margin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Change

open Filter Finset Real WordJet PowerSeries
open Network Network.Diagram
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready Suitable Margin)
open Contact (Words Initial Controlled Valid Realization fill wall form code)
open Cut.Wall (feeAt fee_ge_one)
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Flow.Frame κ}
    {b : Book κ} {t : F.Tone}
    {L j k : ℕ} {H K M ε δ c A E ρ a B W : ℝ}
    {r : Realization b t} {f g h : Words t → Direction}

open Meet (PositiveScale depth window)
open Meet.Weight (Room)

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {w P : ℕ → ℝ} {N : ℕ → ℕ} {R : ℕ → F.Tone → ℝ}
    {p : ℕ → ℕ → List Signal.Mark → X → Direction}
    {C₀ : ℝ}

theorem shrink (hw : PositiveScale l w) (hc : 0 < c) (N : ℕ) (hK : 1 ≤ K)
    {D : ℕ} (hD : 1 ≤ D) :
    ∀ᶠ s in l, let j := depth w D s
      w s^(N+1) ≤ w s^N ∧ w s^(N+1) ≤ 1 ∧
      (exp (-c*j) + w s^(N+1))*K ≤ 1 := by
  have ha := (Whitney.Read.depth_top hw hD).eventually (Contact.close_room hc (2*K))
  have hb := (hw.zero.mul_const (2*K)).eventually_le_const
    (by rw [zero_mul]; exact zero_lt_one)
  filter_upwards [hw.pos,hw.zero.eventually_le_const zero_lt_one,ha,hb]
    with s hs hu hj hy j
  have hp := pow_le_one₀ hs.le hu (n := N)
  have hv : w s^(N+1) ≤ w s := by
    rw [pow_succ]
    exact mul_le_of_le_one_left hs.le hp
  have hm : w s^(N+1) * K ≤ w s * K :=
    mul_le_mul_of_nonneg_right hv (zero_le_one.trans hK)
  refine ⟨?_,hv.trans hu,?_⟩
  · rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hs.le _) hu
  change exp (-c*j) * (2*K) ≤ 1 at hj
  change w s * (2*K) ≤ 1 at hy
  linarith only [hm,hj,hy]

def Uniform (l : Filter ℕ) (w : ℕ → ℝ) (F : Flow.Frame κ) (b : Book κ)
    (p : ℕ → ℕ → List Signal.Mark → X → Direction) (ε A : ℝ) :=
  ∀ k B M : ℕ, ∃ n : ℕ, ∀ᶠ D in atTop, ∀ᶠ s in l,
    let j := depth w D s
    ∀ t, F.size t ≤ B*window w s → ∀ x : X, ‖x‖ ≤ 1 →
    ∀ g : Words t → Direction,
    (∀ u, Ready ε t j u → testNorm k 1 (Contact.probe b p s j t x u - g u) ≤ w s^n) →
    ∃ a K W, Control b t ε j k (Contact.probe b p s j t x) g A (w s^n) (w s^M) a K W

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Change
end
