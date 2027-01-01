module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Link
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Propagate absolute prices and discrepancies through the connected subtraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut kernel)
open Selection.Speed (spacing)
open QFTInfra.Foundation (Point radius)
open QFTInfra.LatticeMaximalCorrelation (shift shift_smul)
open Source.Lattice (Window)
open Source.Insertion (cov drive bulk)
open scoped Topology

variable {F G : Frame} {X Y : Observable} {u v t s a b c d L R : ℝ} {w : Window}
    {x y : Point 2} {z : Site} {f g ω ψ : Point 2 → ℝ}

open WallFilter (m Polar Reading)
open Equator.Quiet.Profile.Insertion (Rate Pricing PositiveSource)
variable {M K H J α ε q l b₁ n : ℝ}

open Price (Paid Packing bundle Hole)
open Single
open Stress.Fixed.Gap
open Stress.Fixed.Construction.WallGate
open Equator.Quiet.Profile.Insertion (CompactSource)
variable {ν : Construction.Mesh.Grid.Law} {i : ℕ} {Z W D U : Finset Site}
    {p₀ p₁ h₀ : Site → ℝ} {C B r : ℝ}

open Source.Expansion (raw)
variable {ι : Type} {b₀ : ι → Hole} {I : Finset ι} {η : ℝ}

namespace Link

variable {x₁ x₂ y₁ y₂ : ℝ} (h : Link L ε x₁ x₂)
include h

theorem nonneg : 0 ≤ L := (abs_nonneg _).trans h.left

theorem mono (he : 0 ≤ ε) (hl : L ≤ K) (hu : ε ≤ η) : Link K η x₁ x₂ :=
  ⟨h.left.trans hl,h.right.trans hl,h.gap.trans
    (mul_le_mul hl hu he (h.nonneg.trans hl))⟩

theorem sub (hy : Link K ε y₁ y₂) : Link (L+K) ε (x₁-y₁) (x₂-y₂) := by
  refine ⟨(abs_sub ..).trans (add_le_add h.left hy.left),
    (abs_sub ..).trans (add_le_add h.right hy.right),?_⟩
  rw [sub_sub_sub_comm,add_mul]
  exact (abs_sub ..).trans (add_le_add h.gap hy.gap)

theorem mul (hy : Link K η y₁ y₂) : Link (L*K) (ε+η) (x₁*y₁) (x₂*y₂) := by
  refine ⟨(abs_mul ..).trans_le (mul_le_mul h.left hy.left (abs_nonneg _) h.nonneg),
    (abs_mul ..).trans_le (mul_le_mul h.right hy.right (abs_nonneg _) h.nonneg),?_⟩
  rw [show x₁*y₁-x₂*y₂ = y₁*(x₁-x₂) + x₂*(y₁-y₂) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul hy.left h.gap (abs_nonneg _) hy.nonneg)
    (mul_le_mul h.right hy.gap (abs_nonneg _) h.nonneg)).trans_eq (by ring)

theorem adjust (he : 0 ≤ ε) (hh : |x₂-y₂| ≤ L*ε) :
    Link (L+L*ε) (2*ε) x₁ y₂ := by
  have hl := mul_nonneg h.nonneg he
  refine ⟨h.left.trans (le_add_of_nonneg_right hl),?_,?_⟩
  · have hi := abs_sub_le y₂ x₂ 0
    rw [sub_zero,sub_zero,abs_sub_comm,add_comm] at hi
    exact hi.trans (add_le_add h.right hh)
  exact (abs_sub_le _ x₂ _).trans ((add_le_add h.gap hh).trans
    (le_trans (le_of_eq (by ring : L*ε+L*ε = L*(2*ε)))
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hl) (by positivity))))

end Link

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
