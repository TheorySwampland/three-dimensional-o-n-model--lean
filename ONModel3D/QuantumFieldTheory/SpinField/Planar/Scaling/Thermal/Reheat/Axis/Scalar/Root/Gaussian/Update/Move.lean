module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Endpoint

/-! Jointly shifting the two grids leaves the signal table in
the coordinates of the root unchanged. Relabeling at zero shift
requires no symmetry assumption on the spin law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Update

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Nets

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law}

private theorem unshift {I J : Type} [Fintype I] [Fintype J]
    {T : Grid.Table I} {U : Grid.Table J} (e : I ≃ J)
    (hr : U.root = e T.root) (hp : ∀ i, U.pos (e i) = T.pos i)
    (hs : ∀ i j σ, U.signal (e i,j) (moveSpin 0 σ) = T.signal (i,j) σ)
    (hv : ∀ i b j σ, U.velocity (e i) b j (moveSpin 0 σ) = T.velocity i b j σ)
    (M : ℝ) (p : Part) (σ : SpinConfiguration 2) :
    Grid.centered ν (Grid.root ν M p U) (moveSpin 0 σ) = Grid.centered ν (Grid.root ν M p T) σ := by
  have h : MeasurePreserving (Posterior.shift 0) ν.toMeasure ν.toMeasure := by
    rw [show (Posterior.shift 0 : SpinConfiguration 2 → SpinConfiguration 2) = id from
      funext move_zero]
    exact MeasurePreserving.id _
  exact (Posterior.matches_shift 0 e hr hp hs hv).centered_eq h M p σ

theorem read_move (p : Part)
    (u : Site) (ω : Sample) (i : Nets.Label) (S : Finset Nets.Label) (σ : SpinConfiguration 2) :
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
    have he := unshift (ν := ν) e hroot hp hs hv
      (N.depth i.1) p (moveSpin (N.anchor ω i) σ)
    rw [move_zero] at he
    unfold Nets.read
    rw [dite_eq_left (hm.mpr hi),dite_eq_left hi]
    rw [hc]
    exact he
  · unfold Nets.read
    rw [dite_eq_right (mt hm.mp hi),dite_eq_right hi]
    rfl

theorem relabel_move (p : Part)
    (u : Site) (ω : Sample) :
    (N.overlay W ν p).Relabel ω (N.move u ω) (N.perm u ω)
      (Equiv.subRight u) (moveSpin u) :=
  ⟨N.anchor_move u ω,fun _ => rfl,N.priority_move u ω,N.cut_move u ω,
    fun i S _ => read_move N W p u ω i S⟩

theorem stationary (p : Part) (r : ℕ) (b : Bool) :
    ((N.overlay W ν p).update b).stage.Stationary Nets.law.toMeasure r := by
  apply Mesh.Root.Update.stationary
  intro u _
  exact ⟨N.move u,N.preserving_move u,
    .of_forall fun ω => (relabel_move N W p u ω).translate b⟩

theorem pure_read
    (p : Part) (ω : Sample) (i : Nets.Label) (hi : N.anchor ω i = 0) :
    N.read W ν p ω i (N.pure ω i) = Grid.centered ν
      (Grid.root ν (N.depth i.1) p (N.design W ν i.1 (N.record i.1 (ω,i)))) := by
  let T := N.design W ν i.1 (N.record i.1 (ω,i))
  let U := N.table W ν ω i (N.pure ω i) (N.pure_self ω i)
  let e := N.pureEquiv ω i
  have hr : U.root = e T.root := by
    apply Subtype.ext
    change i = localTag i 0
    exact Prod.ext rfl (add_zero i.2).symm
  have hp (j : Grid.Net.Index N.k (N.depth i.1)) : U.pos (e j) = T.pos j := by
    change (N.length i.1)⁻¹ • (N.point ω (localTag i j.val) - N.point ω i) =
      Grid.turn (N.record i.1 (ω,i)).1 (Grid.Net.relative N.k j.val)
    rw [point_localTag,inv_smul_smul₀ (N.length_pos _).ne',record_group]
  have hs (j : Grid.Net.Index N.k (N.depth i.1)) (a : Fin 2) (τ : SpinConfiguration 2) :
      U.signal (e j,a) (moveSpin 0 τ) = T.signal (j,a) τ := by
    rw [move_zero]
    exact congrFun (N.channel_eq W ν ω i hi j none a) τ
  have hv (j : Grid.Net.Index N.k (N.depth i.1)) (b : Posterior.Axis)
      (a : Fin 2) (τ : SpinConfiguration 2) :
      U.velocity (e j) b a (moveSpin 0 τ) = T.velocity j b a τ := by
    change N.factor i (localTag i j) b *
      N.readChannel W ν ω i (localTag i j) (some b) a (moveSpin 0 τ) = _
    rw [move_zero, N.factor_same (i := i) (j := localTag i j) rfl,one_mul]
    exact congrFun (N.channel_eq W ν ω i hi j (some b) a) τ
  funext σ
  rw [Nets.read, dite_eq_left (N.pure_self ω i),hi]
  exact unshift e hr hp hs hv (N.depth i.1) p σ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Update
