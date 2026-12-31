module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Tile.Ready
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Iteration.Link
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Choose uniform settings from the floor of the private channel and
the two exponential rates. The projection needs screening on a larger
region than the redraw. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

open Finset Reference
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Real (log exp)
open scoped Classical

namespace Tile

theorem contain (m : ℕ) {R : ℕ} (hR : 1 ≤ R) :
    combine (8*R) m ≤ 8*(2*width m*R) := by
  have hw : m ≤ width m := by unfold width; omega
  have hm := hw.trans (Nat.le_mul_of_pos_right (width m) hR)
  unfold combine
  rw [show 8*R*width m = 8*(width m*R) by ring,
    show 8*(2*width m*R) = 16*(width m*R) by ring]
  omega

def setting (A U : Type) [Fintype A] [Nonempty A] [Fintype U] [Nonempty U]
    (m s j L₀ : ℕ) (D P : ℝ) {κ δ c d : ℝ}
    (hκ : 0 < κ) (hδ : 0 < δ) (hc : 0 < c) (hd : 0 < d) : Trial.Settings where
  s := s
  p := j
  N := 1
  core := 1
  start := max 1 L₀
  κ := floor A U m κ δ
  c := c
  D := max |log δ| D
  P := P
  d := d
  count := by decide
  floor := floor_pos hκ hδ
  guard := hc
  bound := (abs_nonneg _).trans (le_max_left _ _)
  rate := hd

end Tile

namespace Draw.Tape

variable {Ω Θ A B C E : Type} [Fintype Ω] [Fintype Θ] {s m R R' j L L' : ℕ}
    {W : Tape Ω Θ A B C E s m R} {J : Trial.Joint Ω Θ A B R' R} {D D' c κ : ℝ}

theorem guard_of_deep (hD : D ≤ D')
    (h : ∀ t (e : Task s R), e.2.val ∈ box (3*R+2*L) →
      Deep J.Q.mass (W.ports j t e) e.2.val 0 L (D*(1+(L:ℝ))^3*exp (-(c*L)))) :
    W.Guarded J j L c D' := by
  intro t e he A Y Z _ f a g ht
  exact (h t e (Critical.Cut.box_subset (by omega) he) f a g ht).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD (by positivity)) (Real.exp_pos _).le)

variable [Nonempty A] [MeasurableSpace A] [MeasurableSpace B]
    {p : Letters A} {q : Letters B} {F : ∀ k, Word A k → ℝ}

theorem Presents.enlarge (h : W.Presents J p q F j L L' L κ D) (hD : D ≤ D') :
    W.Presents J p q F j L L' L κ D' :=
  { h with bounded := fun x => (h.bounded x).trans hD }

end Draw.Tape

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
