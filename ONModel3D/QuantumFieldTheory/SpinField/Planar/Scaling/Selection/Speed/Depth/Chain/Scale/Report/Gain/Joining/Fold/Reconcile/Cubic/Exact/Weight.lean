module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Orbit.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Direction

/-! A signed list of physical templates can be evaluated in any module of
formal series. The real weights enter as constant series. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic.Exact

open Finset Network WordJet PowerSeries
open Recovery.Letter.Restart.Symmetry (Group3)
open Network.Eliminate (Label turnList turned)
open scoped Classical

variable {A E E' κ : Type} [AddCommGroup E] [Module Direction E]
    [AddCommGroup E'] [Module Direction E'] [Fintype κ]
    {u v : ℝ} {a : Group3}

def evaluate (z : A → E) : (A →₀ ℝ) →+ E :=
  Finsupp.liftAddHom fun i => {
    toFun := fun r => C r • z i
    map_zero' := by rw [map_zero,zero_smul]
    map_add' := fun r s => by rw [map_add,add_smul] }

theorem evaluate_apply (z : A → E) (w : A →₀ ℝ) :
    evaluate z w = ∑ i ∈ w.support, C (w i) • z i := rfl

theorem evaluate_single (z : A → E) (i : A) (r : ℝ) :
    evaluate z (Finsupp.single i r) = C r • z i := by
  rw [evaluate,Finsupp.liftAddHom_apply_single]
  rfl

theorem evaluate_smul (z : A → E) (r : ℝ) (w : A →₀ ℝ) :
    evaluate z (r • w) = C r • evaluate z w := by
  induction w using Finsupp.induction_linear with
  | zero => rw [smul_zero,map_zero,smul_zero]
  | add x y hx hy => rw [smul_add,map_add,map_add,hx,hy,smul_add]
  | single i c =>
    rw [Finsupp.smul_single,smul_eq_mul,evaluate_single,evaluate_single,map_mul,mul_smul]

theorem evaluate_turn (z : Label u v → E) (y : Label u v → E') (M : E →ₗ[Direction] E')
    (h : ∀ w, M (z w) = C (Letter.Packet.Field.Annulus.Symmetry.factor a.2 w.val.label) •
      y (turned a w)) (c : Label u v →₀ ℝ) :
    M (evaluate z c) = evaluate y (turnList a c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x b hx hb => simp only [map_add,hx,hb]
  | single i r =>
    rw [evaluate_single,map_smul,h,turnList,Finsupp.linearCombination_single,
      evaluate_smul,evaluate_smul,evaluate_single,map_one,one_smul]

theorem evaluate_rotation (z : Label u v → E) (y : Label u v → E') (M : E →ₗ[Direction] E')
    (h : ∀ w, M (z w) = C (Letter.Packet.Field.Annulus.Symmetry.factor a.2 w.val.label) •
      y (turned a w)) (T : Matrix κ κ ℝ) (c : κ → Label u v →₀ ℝ) (k : κ)
    (hc : turnList a (c k) = ∑ i, T i k • c i) :
    M (evaluate z (c k)) = ∑ i, C (T i k) • evaluate y (c i) := by
  rw [evaluate_turn z y M h,hc,map_sum]
  exact sum_congr rfl fun i _ => evaluate_smul y _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic.Exact
end
