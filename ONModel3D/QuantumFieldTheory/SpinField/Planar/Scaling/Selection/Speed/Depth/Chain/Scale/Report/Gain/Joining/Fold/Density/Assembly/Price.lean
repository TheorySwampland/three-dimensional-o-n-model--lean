module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Scope.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Far.Guard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Transition.Cost
import Mathlib.Tactic.Positivity

/-! Collect the costs of truncating, transporting and completing the extensive insertion on one panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Assembly

open Finset Reference Filter
open Real (exp)
open Meet (PositiveScale window)
open Actual.Ancestor.Shift.Scale (Bounded Rapid radius bounded_radius rapid_radius constant positive)
open Scope (volume volume_one count)
open scoped Classical

variable {l : Filter ℕ} {a : ℕ → ℝ} {k r m n N M h P u : ℕ}

def need (k r : ℕ) := max (2*(2*(2*(2*r)))) (Far.order k r)

theorem enough (k r : ℕ) : 2*(2*(2*(2*r))) ≤ need k r := le_max_left ..
theorem far (k r : ℕ) : Far.order k r ≤ need k r := le_max_right ..

def size (Q A : ℝ) := 1 + Q*A

def loose (Q A F : ℝ) := F + size Q A + size Q A

def spill (k : ℕ) (Q A F B D E H : ℝ) :=
  Estimate.charge k B * (Q*E) * D + Far.fee k * (loose Q A F ^ (k+1)*D*H)

def carry (Q B E J : ℝ) := Q*J + B*(Q*E) + Q*E

theorem size_one {Q A : ℝ} (hQ : 0 ≤ Q) (hA : 0 ≤ A) : 1 ≤ size Q A :=
  le_add_of_nonneg_right (mul_nonneg hQ hA)

theorem loose_one {Q A F : ℝ} (hQ : 0 ≤ Q) (hA : 0 ≤ A) (hF : 0 ≤ F) :
    1 ≤ loose Q A F := by
  have he := size_one hQ hA
  exact he.trans (le_add_of_nonneg_left (add_nonneg hF (zero_le_one.trans he)))

theorem spill_pos {Q A F B D E H : ℝ} (k : ℕ)
    (hQ : 0 < Q) (hA : 0 < A) (hF : 0 ≤ F) (hB : 0 < B) (hD : 0 < D)
    (hE : 0 < E) (hH : 0 < H) : 0 < spill k Q A F B D E H := by
  have h₁ := Scope.charge_pos k hB
  have h₂ := Far.fee_pos k
  have h₃ := zero_lt_one.trans_le (loose_one hQ.le hA.le hF)
  unfold spill
  positivity

theorem carry_pos {Q B E J : ℝ} (hQ : 0 < Q) (hB : 0 < B) (hE : 0 < E) (hJ : 0 < J) :
    0 < carry Q B E J := by unfold carry; positivity

variable {Q A F B D E H J : ℕ → ℝ}

theorem size_bound (ha : PositiveScale l a) (hQ : Bounded l a Q) (hA : Bounded l a A) :
    Bounded l a (fun s => size (Q s) (A s)) :=
  (constant ha zero_le_one).add (hQ.mul hA) ha

theorem spill_rapid (ha : PositiveScale l a) (k : ℕ) (hQ : Bounded l a Q)
    (hA : Bounded l a A) (hF : Bounded l a F) (hB : Bounded l a B) (hD : Bounded l a D)
    (hE : Rapid l a E) (hH : Rapid l a H) :
    Rapid l a (fun s => spill k (Q s) (A s) (F s) (B s) (D s) (E s) (H s)) := by
  have hW := size_bound ha hQ hA
  have hZ := (hF.add hW ha).add hW ha
  exact (((Scope.charge ha hB k).times (hQ.times hE)).mul hD).add
    ((constant ha (Far.fee_pos k).le).times (((hZ.pow (k+1)).mul hD).times hH)) ha

theorem carry_rapid (ha : PositiveScale l a) (hQ : Bounded l a Q) (hB : Bounded l a B)
    (hE : Rapid l a E) (hJ : Rapid l a J) :
    Rapid l a (fun s => carry (Q s) (B s) (E s) (J s)) :=
  ((hQ.times hJ).add (hB.times (hQ.times hE)) ha).add (hQ.times hE) ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Assembly
end
