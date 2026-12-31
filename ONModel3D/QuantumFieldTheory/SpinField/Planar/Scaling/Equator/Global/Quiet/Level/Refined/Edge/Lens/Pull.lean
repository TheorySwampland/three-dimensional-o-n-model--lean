module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Edge.Lens.Slope
import Mathlib.Tactic.Positivity

/-! Apply a translated inversion and similarity to all three open sets of a two-disk test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge

open Filter Metric Set
open Complex (I)
open Corner Corner.Thin
open scoped ComplexConjugate ENNReal Topology
open UniqueCFT.Entropy.PulseWord.Algebra (chargeAt)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Pulse (above)

variable {a b p q z : ℂ} {r s c C h : ℝ}

open UniqueCFT.Modular

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {P Q Z : Set ℂ}

namespace Lens

private theorem affine (N : Network G) {u : ℂ} (hu : u ≠ 0) (v : ℂ) :
    Moves G (fun x => u*x+v) := by
  have hp := norm_pos_iff.mpr hu
  let a : Circle := ⟨‖u‖⁻¹ • u,by
    change ‖u‖⁻¹ • u ∈ sphere (0:ℂ) 1
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hp.ne']⟩
  have he : (fun x => u*x+v) = shift a ‖u‖ v := by
    funext x
    rw [shift,rotation_apply,← smul_mul_assoc]
    change u*x+v = (‖u‖ • ‖u‖⁻¹ • u)*x+v
    rw [smul_inv_smul₀ hp.ne']
  rw [he]
  exact fun {_ _ _} => N.move a hp v

def undo (a p q z : ℂ) :=
  (-I*conj (p-a))⁻¹*z + Corner.flip (q-p)

def away (a p q z : ℂ) := Corner.flip (undo a p q z) + p

theorem recover (ha : p ≠ a) (q z : ℂ) : fan a p q (away a p q z) = z := by
  have hn : -I*conj (p-a) ≠ 0 := by
    exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
      (by simpa only [ne_eq,map_eq_zero] using sub_ne_zero.mpr ha)
  rw [fan,away,add_sub_cancel_right,flip_twice,undo,add_sub_cancel_right,mul_inv_cancel_left₀ hn]

private theorem undo_continuous (a p q : ℂ) : Continuous (undo a p q) :=
  (continuous_const.mul continuous_id).add continuous_const

theorem pull (N : Network G) (ha : p ≠ a)
    {R U V : Set ℂ} (d : Changes R U V P Q Z) (hq : p ∉ Q) (hz : p ∉ Z) (q : ℂ) :
    let F := away a p q
    Changes (F ⁻¹' R) (F ⁻¹' U) (F ⁻¹' V) (F ⁻¹' P) (F ⁻¹' Q) (F ⁻¹' Z) ∧
      fare G P Q Z = fare G (F ⁻¹' P) (F ⁻¹' Q) (F ⁻¹' Z) := by
  let f := fun z : ℂ => z+p
  have hc : Continuous f := continuous_id.add continuous_const
  have hm : Moves G f := by
    rw [show f = shift 1 1 p by funext; simp [f,shift]]
    exact fun {_ _ _} => N.move 1 one_pos p
  have ho {A : Set ℂ} (hA : IsOpen A) (hn : p ∉ A) : IsOpen (Corner.flip ⁻¹' (f ⁻¹' A)) :=
    isOpen_flip (hA.preimage hc) (by simpa only [mem_preimage,f,zero_add] using hn)
  have hn₀ {A : Set ℂ} (hA : p ∉ A) : 0 ∉ f ⁻¹' A := by
    simpa only [mem_preimage,f,zero_add] using hA
  have hp : p ∉ P := fun h => hq (d.mono h)
  have hn : -I*conj (p-a) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
      (by simpa only [ne_eq,map_eq_zero] using sub_ne_zero.mpr ha)
  have hu : Moves G (undo a p q) := affine N (inv_ne_zero hn) _
  have hOp {A : Set ℂ} (hA : IsOpen A) (hn : p ∉ A) : IsOpen (away a p q ⁻¹' A) :=
    (ho hA hn).preimage (undo_continuous _ _ _)
  exact ⟨Corner.Chart.pull _ d (hOp d.first hp) (hOp d.second hq) (hOp d.test hz),
    (hm d.first d.second d.test).trans ((moves_flip N.circles N.unit
      (d.first.preimage hc) (d.second.preimage hc) (d.test.preimage hc)
      (hn₀ hp) (hn₀ hq) (hn₀ hz)).trans (hu (ho d.first hp) (ho d.second hq) (ho d.test hz)))⟩

end Lens

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge
end
