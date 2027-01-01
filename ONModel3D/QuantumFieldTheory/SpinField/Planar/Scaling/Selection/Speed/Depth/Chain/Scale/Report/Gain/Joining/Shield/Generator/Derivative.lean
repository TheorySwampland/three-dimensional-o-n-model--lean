module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Generator.Natural

/-! Construct every derivative from the zero-order reading and
the insertion kernels. No boundedness hypothesis on the degree of
the input graph is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Activation.Record

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Start

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ : Wide} {B : ℝ} {X : Finset Site} (D : Record F W η θ B X)

def insertRow (a : Wide) (i : ℕ) (f : Table.Map W) : Table.Map W :=
  let u := fun w => N.eval W (D.run a i w) f
  if h : ∃ C : ℝ, ∀ w, ‖u w‖ ≤ C then
    Table.ofBound u (D.test a i f) h.choose h.choose_spec
  else 0

theorem insertRow_eq (hn : D.Natural) {T : Wide → Table.Map W} (ht : D.Matches T)
    (a : Wide) (ha : η.val < a.val) (hb : a.val ≤ θ.val) (i : ℕ) (w : W) :
    D.insertRow a i (T a) w = N.eval W (D.run a i w) (T a) := by
  simp only [insertRow,dite_eq_left (D.narrow_bound hn ht i ha hb),Table.ofBound_apply]

def jet (f : Wide → Table.Map W) : ℕ → Wide → Table.Map W
  | 0 => f
  | m+1 => fun a => ((m+1:ℕ):ℝ)⁻¹ •
      ∑ i ∈ range (m+1), D.insertRow a i (jet f (m-i) a)
termination_by m => m
decreasing_by omega

variable (f : Wide → Table.Map W)

theorem jet_succ (m : ℕ) (a : Wide) (w : W) :
    D.jet f (m+1) a w = ((m+1:ℕ):ℝ)⁻¹ *
      ∑ i ∈ range (m+1), D.insertRow a i (D.jet f (m-i) a) w := by
  rw [jet]
  change Table.eval w (((m+1:ℕ):ℝ)⁻¹ • ∑ i ∈ range (m+1), D.insertRow a i (D.jet f (m-i) a)) = _
  rw [map_smul,smul_eq_mul,map_sum]
  rfl

theorem jet_matches (hn : D.Natural) (hf : D.Matches f) (m : ℕ) :
    D.Matches (D.jet f m) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => rw [jet]; exact hf
    | succ m =>
      intro a b ha hab hb w
      rw [jet_succ,jet_succ,mul_left_comm,mul_sum]
      refine congrArg _ (sum_congr rfl fun i _ => ?_)
      have ht := ih (m-i) (by omega)
      rw [D.insertRow_eq hn ht a ha (hab.trans hb),D.insertRow_eq hn ht b (ha.trans_le hab) hb]
      exact (hn a b ha hab hb i w _ _ (ht a b ha hab hb)).symm

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
