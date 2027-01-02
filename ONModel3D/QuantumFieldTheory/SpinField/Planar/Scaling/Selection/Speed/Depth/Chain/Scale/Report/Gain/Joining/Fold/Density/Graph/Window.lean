module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Recovery
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.ReadingPrice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Read.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Allowance
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A replacement made after summing the sites only needs a fixed power of the observation scale. Choose the exponent of the ordinary price after fixing the common depth multiplier. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph

open Filter Finset Real WordJet PowerSeries
open Network Network.Diagram
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready Suitable Margin)
open Contact (Words Initial Controlled Valid Realization fill wall form code)
open scoped Classical Topology

variable {κ α β : Type} [Fintype κ] [DecidableEq κ] {F : Flow.Frame κ}
    {b : Book κ} {t : F.Tone}
    {L j k s : ℕ} {H K M ε δ c K' : ℝ}
    {r : Realization b t} {f g : Words t → Direction}
open Meet (PositiveScale depth window)
open Meet.Weight (Room)
open Cut.Wall (feeAt fee_ge_one)
open Contact (fraction gain_room)
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {w P : ℕ → ℝ} {N : ℕ → ℕ} {R : ℕ → F.Tone → ℝ}
    {p : ℕ → ℕ → List Signal.Mark → X → Direction}
    {B D : ℕ} {V C₀ C₁ : ℝ}

def rate (k D : ℕ) := fraction k (((D:ℝ)+1)⁻¹/2)

theorem rate_pos (k D : ℕ) : 0 < rate k D :=
  Contact.fraction_pos k (by positivity)

theorem reserve (hw : PositiveScale l w) (hV : 0 ≤ V) (k B R : ℕ) :
    ∃ n : ℕ, ∀ D ≥ 1, ∀ M ≥ (1:ℝ), ∀ A ≥ (1:ℝ), ∀ᶠ s in l,
      let j := depth w D s
      let m := M*exp (rate k D*j)
      1 ≤ m ∧ ∀ u ≤ B*window w s,
        (m*A)^k * (w s^n*exp (V*u)) ≤ w s^R := by
  obtain ⟨n,hn⟩ := Whitney.absorb hw (1+V*B) 1 R
  refine ⟨n,fun D hD M hM A hA => ?_⟩
  let c := ((D:ℝ)+1)⁻¹
  have hc : 0 < c := by unfold c; positivity
  have hh := (Whitney.Read.depth_top hw hD).eventually (gain_room hA hM hc k)
  filter_upwards [hn,hw.upper_depth D,hh,hw.pos] with s hs hu hm hp j m
  obtain ⟨h₁,_,h₃⟩ := hm
  refine ⟨h₁,fun u h => ?_⟩
  have h₂ : c/((k:ℝ)+1)*j ≤ window w s := by
    refine (mul_le_mul_of_nonneg_right (div_le_self hc.le (by simp)) (Nat.cast_nonneg _)).trans ?_
    refine (mul_le_mul_of_nonneg_left hu hc.le).trans_eq ?_
    exact inv_mul_cancel_left₀ (by positivity) _
  have h₄ : (m*A)^k ≤ exp (window w s) := by
    refine (le_mul_of_one_le_right
      (pow_nonneg (mul_nonneg (zero_le_one.trans h₁) (zero_le_one.trans hA)) _)
      (by norm_num : (1:ℝ) ≤ 8)).trans (h₃.trans ?_)
    exact exp_le_exp.mpr h₂
  refine (mul_le_mul_of_nonneg_right h₄ (mul_nonneg (pow_nonneg hp.le n) (exp_pos _).le)).trans ?_
  rw [mul_comm (w s^n),← mul_assoc,← exp_add]
  refine hs _ ?_
  rw [Nat.cast_one,one_mul,add_mul,one_mul,mul_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h hV)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph
end
