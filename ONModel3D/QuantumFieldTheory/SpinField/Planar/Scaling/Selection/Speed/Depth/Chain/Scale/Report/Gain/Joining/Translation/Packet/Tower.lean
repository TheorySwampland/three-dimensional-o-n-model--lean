module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Finish
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Launch

/-! No partition logarithm is needed when the vacuum is retained as a mode. At each layer the whole unmarked sum agrees with the next one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology


variable {m : ℕ} {H r u δ : ℝ} {S P D T : Finset (Finset Site)}
    {C : Finset (Finset (Finset Site))} {Y : Finset Site}

open Vacuum (available distant)
variable {M : Finset Site}

open Shield.Frontier.Letter (Mesh Register)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Precision.Count (Connected)
open Real (exp)

open Vacuum (pieces)
open Attach (Layers)
variable {A : Type} [MeasurableSpace A] [Fintype A] [Nonempty A]
    {U : Tilt A} {t : ℂ} {j n k L : ℕ} {B c a K v : ℝ}

structure Tower {A : Type} [MeasurableSpace A] [Fintype A] [Nonempty A]
    (U : Tilt A) (t : ℂ) (H : ℝ) (m n k : ℕ) (c : ℝ) where
  radius : ℝ
  spread : ℝ
  slack : ℝ
  geometry : Geometry m H radius spread slack
  charge : 0 ≤ c
  live : 1 ≤ n
  sites : ℕ → Finset Site
  start : sites 1 = U.zone
  parents : ∀ j, 1 ≤ j → j < n → (sites j).image (Block.index 0 m) ⊆ sites (j+1)
  z : ℕ → Reading
  first : z 1 = unmarked U t
  transfer : ∀ j, 1 ≤ j → j < n →
    Transfer m H (pieces (lattice H) (sites j)) (pieces (lattice H) (sites (j+1))) (z j) (z (j+1))
  cost : Finset Site → ℝ
  nonnegative : ∀ X, 0 ≤ cost X
  small : ∑ X ∈ pieces (lattice H) (sites n), exp (c*k)*cost X ≤ Real.log (3/2)
  empty : z n ∅ = 1
  top : ∀ T ∈ packets H (pieces (lattice H) (sites n)), T ≠ ∅ → ‖z n T‖ ≤ ∏ X ∈ T, cost X

namespace Tower

variable (x : Tower U t H m n k c)

def labels (j : ℕ) := pieces (lattice H) (x.sites j)

theorem connected (j : ℕ) : ∀ X ∈ x.labels j, Connected H X :=
  fun _ => piece_connected x.geometry.positive.le

theorem includes (h : 1 ≤ j) (hj : j < n) : Includes m H (x.labels j) (x.labels (j+1)) :=
  first_includes m H (x.parents j h hj)

theorem total_at (h : 1 ≤ j) (hj : j ≤ n) :
    total H (x.labels j) (x.z j) = total H (x.labels n) (x.z n) := by
  induction hj using Nat.decreasingInduction with
  | self => rfl
  | of_succ i hi ih =>
    exact ((x.transfer i h hi).total_eq x.geometry (x.includes h hi)
      (x.connected _)).trans (ih (Nat.le_succ_of_le h))

include x in
theorem nonzero [MeasurableSingletonClass A] : U.partition t ≠ 0 := by
  have he := x.total_at le_rfl x.live
  rw [labels,x.start,x.first,full U t x.geometry.positive.le] at he
  rw [he]
  exact terminal_ne (Real.one_le_exp_iff.mpr (mul_nonneg x.charge (Nat.cast_nonneg _)))
    x.nonnegative x.small x.empty x.top

end Tower

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
