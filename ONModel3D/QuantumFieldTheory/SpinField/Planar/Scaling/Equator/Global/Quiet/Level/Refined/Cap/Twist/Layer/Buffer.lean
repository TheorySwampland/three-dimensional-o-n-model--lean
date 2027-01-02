module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Layer.Main
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Window.Cross
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A single quantitative buffer ensures both separation of
opposite sides and retention of every crossing window in the belt. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Layer

open Set Metric
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {Ω x : H}
    {P Q R B : VonNeumannAlgebra H} {I E O T V : Set ℂ}
    {c : ℂ} {s r i o : ℝ}

open Cell (InteriorExact ExteriorExact Resolves index algebra tile)
open UniqueCFT.Entropy.PulseWord.Algebra (join_le join_mono)

variable {A : Set ℂ} {ι : Type} [DecidableEq ι] [Fintype ι] {D : ι → Set ℂ}

variable {a δ ρ : ℝ}

def Buffer (I E : Set ℂ) (δ : ℝ) : Prop :=
  ∀ x ∈ closure I, ∀ y ∉ E, δ ≤ dist x y

theorem empty (δ : ℝ) (E : Set ℂ) : Buffer ∅ E δ := by
  intro x hx
  simp only [closure_empty,notMem_empty] at hx

theorem disks (hi : E ⊆ ball c i) (hu : δ ≤ o-i) :
    Buffer E (ball c o) δ := by
  intro x hx y hy
  have hx' := mem_closedBall.mp (closure_ball_subset_closedBall (closure_mono hi hx))
  have hy' := le_of_not_gt (mt mem_ball.mpr hy)
  linarith only [hu,hx',hy',dist_triangle y x c,dist_comm x y]

theorem annulus (hi : Buffer I E δ) (ho : Buffer E O δ)
    (ha : 18*a < δ) : Margin E (O \ closure I) a := by
  intro x hx y hy z hz hw
  exact ⟨by_contra fun h => by linarith only [ha,ho x (subset_closure hx) z h,dist_comm x z,hz],
    fun h => by linarith only [ha,hi z h y hy,hw]⟩

theorem root {κ d : ℝ} (h : Pair M κ c r d i o) :
    Buffer (ball c i) (ball c r) (32*d) ∧ Buffer (ball c r) (ball c o) (32*d) :=
  ⟨disks Subset.rfl h.left.1.le,disks Subset.rfl h.right.1.le⟩

theorem edge (hi : E ⊆ ball c (r*ρ)) (hρ : ρ ≤ 1) (hs : s ≤ r) :
    Buffer E (ball c r) ((1-ρ)*s) :=
  disks hi (by linarith only [mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hρ)])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Layer
end
