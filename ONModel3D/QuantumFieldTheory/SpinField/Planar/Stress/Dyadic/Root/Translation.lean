module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Table

/-! Translating both nets leaves the table in the local coordinates of
the old root unchanged. The final spin translation restores its absolute
position on the lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open NonGaussian

namespace Nets

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law}

theorem move_zero (σ : SpinConfiguration 2) : moveSpin 0 σ = σ := by
  funext i
  simp [moveSpin]

theorem readChannel_move (u : Site) (ω : Sample) (i j : Label)
    (b : Option Posterior.Axis) (a : Fin 2) :
    N.readChannel W ν (N.move u ω) (N.perm u ω i) (N.perm u ω j) b a =
      N.readChannel W ν ω i j b a := by
  rw [readChannel,readChannel,N.height_move,N.point_move,N.anchor_move,map_sub,
    sub_sub_sub_cancel_right]
  rfl

theorem read_move (hν : IsFreeBoundaryState betaChi ν) (p : Part)
    (u : Site) (ω : Sample) (i : Label) (S : Finset Label) (σ : SpinConfiguration 2) :
    N.read W ν p (N.move u ω) (N.perm u ω i) (S.map (N.perm u ω).toEmbedding)
      (moveSpin u σ) = N.read W ν p ω i S σ := by
  let f := N.perm u ω
  have hm : f i ∈ S.map f.toEmbedding ↔ i ∈ S := Finset.mem_map' _
  by_cases hi : i ∈ S
  · let T := N.table W ν ω i S hi
    let U := N.table W ν (N.move u ω) (f i) (S.map f.toEmbedding) (hm.mpr hi)
    let e := Finset.equivMap f.toEmbedding S
    have hroot : U.root = e T.root := rfl
    have hp (j : ↥S) : U.pos (e j) = T.pos j := by
      change (N.length i.1)⁻¹ • (N.point (N.move u ω) (N.perm u ω j) -
        N.point (N.move u ω) (N.perm u ω i)) = _
      rw [point_move, point_move, sub_sub_sub_cancel_right]
      rfl
    have hs (j : ↥S) (a : Fin 2) (τ : SpinConfiguration 2) :
        U.signal (e j,a) (moveSpin 0 τ) = T.signal (j,a) τ := by
      rw [move_zero]
      exact congrFun (N.readChannel_move W u ω i j none a) τ
    have hv (j : ↥S) (b : Posterior.Axis) (a : Fin 2) (τ : SpinConfiguration 2) :
        U.velocity (e j) b a (moveSpin 0 τ) = T.velocity j b a τ := by
      change (N.factor i j b • N.readChannel W ν (N.move u ω)
        (N.perm u ω i) (N.perm u ω j) (some b) a) (moveSpin 0 τ) = _
      rw [move_zero,readChannel_move]
      rfl
    have hc : moveSpin (N.anchor (N.move u ω) (f i)) (moveSpin u σ) =
        moveSpin (N.anchor ω i) σ := by
      unfold f
      rw [anchor_move]
      funext j
      change σ (u + (N.anchor ω i - u + j)) = σ (N.anchor ω i + j)
      congr 1
      abel
    have he := Posterior.centered_translate hν 0 e hroot hp hs hv
      (N.depth i.1) p (moveSpin (N.anchor ω i) σ)
    rw [move_zero] at he
    unfold read
    rw [dite_eq_left (hm.mpr hi),dite_eq_left hi]
    rw [hc]
    exact he
  · unfold read
    rw [dite_eq_right (mt hm.mp hi),dite_eq_right hi]
    rfl

theorem relabel_move (hν : IsFreeBoundaryState betaChi ν) (p : Part)
    (u : Site) (ω : Sample) :
    (N.overlay W ν p).Relabel ω (N.move u ω) (N.perm u ω)
      (Equiv.subRight u) (moveSpin u) :=
  ⟨N.anchor_move u ω,fun _ => rfl,N.priority_move u ω,N.cut_move u ω,
    fun i S _ => N.read_move W hν p u ω i S⟩

theorem stationary (hν : IsFreeBoundaryState betaChi ν) (p : Part) (r : ℕ) (b : Bool) :
    ((N.overlay W ν p).update b).stage.Stationary law.toMeasure r := by
  apply Update.stationary
  intro u _
  exact ⟨N.move u,N.preserving_move u,
    .of_forall fun ω => (N.relabel_move W hν p u ω).translate b⟩

end Nets

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
