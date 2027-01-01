module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Rail.Partition
import Mathlib.Tactic.Linarith

/-! Cut the disk by a finite cover, trimming the covering balls
to the disk before forming the membership partition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Rail

open Set Metric
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Refined.Blend (Growth)
open Refined.Cell (tile algebra pack)
open Refined.Transverse (Circles pack_single)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {Ω x : H} {P Q R X L : VonNeumannAlgebra H} {W : Set ℂ → VonNeumannAlgebra H}
    {ι : Type} [DecidableEq ι] [Fintype ι] {M : Finset ι → VonNeumannAlgebra H}
    {A N S : Set ℂ} {D : ι → Set ℂ} {p c : ℂ} {r b d : ℝ}

theorem cover (m : Seamless W) (ha : IsOpen A) (hb : Bornology.IsBounded A)
    (hc : Circles (frontier A)) (hd : 0 < d) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (D : ι → Set ℂ), Cell.Chart W A D ∧
      (∀ i, Circles (frontier (D i))) ∧ Cell.Fine (tile A D) d := by
  classical
  obtain ⟨B,hB,hk⟩ := Cell.covering hb hd
  let _ := hB.fintype
  let F (z : B) := A ∩ ball z.val (d/2)
  have hg (z : B) : Circles (frontier (F z)) := hc.frontier_inter (Circles.ball _ (half_pos hd))
  have ho (z : B) : IsOpen (F z) := ha.inter isOpen_ball
  refine ⟨B,inferInstance,inferInstance,F,
    ⟨m,ha,hb,ho,fun _ => inter_subset_left,fun z => (hg z).seam m isClosed_frontier⟩,hg,?_⟩
  intro S z hz w hw
  obtain ⟨u,hu,hzu⟩ := mem_iUnion₂.mp (hk hz.1)
  let i : B := ⟨u,hu⟩
  have he : Cell.code F z = Cell.code F w :=
    ((Cell.tile_mem ho).mp hz).2.2.trans ((Cell.tile_mem ho).mp hw).2.2.symm
  have hi : i ∈ Cell.code F z := Cell.code_mem.mpr ⟨hz.1,hzu⟩
  rw [he] at hi
  have hw' : w ∈ ball u (d/2) := (Cell.code_mem.mp hi).2
  linarith only [mem_ball.mp hzu,mem_ball.mp hw',dist_triangle_right z w u]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Rail
end
