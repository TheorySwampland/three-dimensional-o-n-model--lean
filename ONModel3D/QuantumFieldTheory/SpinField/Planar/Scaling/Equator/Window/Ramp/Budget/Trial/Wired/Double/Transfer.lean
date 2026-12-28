module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Double.Transfer.Pin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Exterior.Shell
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Exterior.Shell
import Mathlib.Tactic.Linarith

/-! Transfer the pinned second Fourier coefficient to the rim of a larger lattice cube. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Double

open Critical StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian NonGaussian.Bridge
open Thermal.Length Thermal.Length.Arrival Thermal.Length.Weak
open Thermal.Ring (identify)
open Thermal.Ring.Patch (oneRoot)
open Current.Twist.Row.Jump (four_formula)

open Thermal.Length.Weak.Exterior (outside rim rim_mem outside_mem outside_miss)
open XY.Current (moveBond internalBonds mem_internal)
open StatisticalMechanics.Stiffness.Shell (norm_target)

variable {β : ℝ} {N K R M : ℕ}

theorem diagonal_rim (hb : 0 ≤ β) (hK : 32 ≤ K) (hR : 1 ≤ R) (hM : K*R ≤ M)
    (x : ↥(box M)) (hx : x.val ∈ box (2*R)) :
    diagonal (freeGraph hb (box M)) (outside K R M) x ≤
      diagonal (freeGraph hb (box M)) (rim hM) x := by
  apply diagonal_shrink _ (fun i h => ((rim_mem hM i).mp h).1) _ _ x (outside_miss hK hR hx)
  · intro e
    refine Exterior.edge_in hK hR hM ?_
    change ‖e.val.1‖ ≤ ‖StatisticalMechanics.target e.val‖ + 1
    linarith only [(abs_le.mp (norm_target e.val)).1]
  intro e
  refine Exterior.edge_in hK hR hM ?_
  change ‖StatisticalMechanics.target e.val‖ ≤ ‖e.val.1‖ + 1
  linarith only [(abs_le.mp (norm_target e.val)).2]

/-- Translate the observation to the origin of a common free volume.
Every original pin then lies in the wired exterior, whose rim suffices. -/
theorem transfer (hb : 0 ≤ β) (hK : 32 ≤ K) (hR : 1 ≤ R) (hM : K*R ≤ M) (hN : 2*N ≤ M)
    (S : Finset ↥(box N)) (x : ↥(box N))
    (hS : ∀ i ∈ S, (↑(K*R:ℕ):ℝ) ≤ ‖i.val-x.val‖)
    (x' : ↥(box M)) (hx : x'.val = 0) :
    diagonal (freeGraph hb (box N)) S x ≤ diagonal (freeGraph hb (box M)) (rim hM) x' := by
  let d := -x.val
  have hm (z : Site) (hz : z ∈ box N) : d + z ∈ box M := by
    rw [mem_box_norm]
    have hh : ‖d‖ ≤ (N:ℝ) := (norm_neg x.val).trans_le (mem_box_norm.mp x.property)
    have he : (2:ℝ)*N ≤ M := by exact_mod_cast hN
    linarith only [hh,mem_box_norm.mp hz,norm_add_le d z,he]
  let ι : ↥(box N) ↪ ↥(box M) :=
    (Equiv.addLeft d).toEmbedding.subtypeMap hm
  have hi (i : ↥(box N)) : (ι i).val = i.val - x.val := by
    change -x.val + i.val = _
    abel
  have hk (e : LatticeBond) (he : e ∈ internalBonds (box N)) :
      moveBond d e ∈ internalBonds (box M) := by
    obtain ⟨hl,hr⟩ := mem_internal.mp he
    have ht : target (moveBond d e) = d + target e := add_assoc _ _ _
    exact mem_internal.mpr ⟨hm _ hl,ht.symm ▸ hm _ hr⟩
  let κ : ↥(internalBonds (box N)) ↪ ↥(internalBonds (box M)) :=
    (moveBond d).toEmbedding.subtypeMap hk
  have hs (i : ↥(box N)) (h : i ∈ S) : ι i ∈ outside K R M := by
    rw [outside_mem,hi]
    intro he
    have h₁ : K*R ≤ (K-1)*R-1 := Nat.cast_le.mp ((hS i h).trans (mem_box_norm.mp he))
    have h₂ := Nat.mul_le_mul_right R (Nat.sub_le K 1)
    have h₃ := Nat.mul_le_mul_right R hK
    omega
  have hu := diagonal_embedding (freeGraph hb (box N)) (freeGraph hb (box M)) ι κ
    (fun _ => rfl) (fun _ => Subtype.ext (add_assoc _ _ _)) (fun _ => le_rfl) hs x
  rw [show ι x = x' from Subtype.ext (by rw [hi,hx,sub_self])] at hu
  exact hu.trans (diagonal_rim hb hK hR hM x' (by rw [hx,mem_box_norm,norm_zero]; positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Double
