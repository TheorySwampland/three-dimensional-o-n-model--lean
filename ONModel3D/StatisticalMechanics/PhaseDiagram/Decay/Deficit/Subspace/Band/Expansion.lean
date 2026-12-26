module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Band.Choice
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Length.Fine
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Mix.Piece

/-! Telescoping each ordinary residual and each unprojected exceptional field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open Finset MeasureTheory Table.Moment

variable {A ε b : ℝ} {R r k f : ℕ} {p : ℤ} {M : Mesh A R r p ε}
    {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
    {T : Finset (Fin f)} {l : Fin f → Fin M.B}

namespace Basis

variable (P : Basis M k b) {Ω : Type} (Q : Site → Ω → ℝ)

def read (x : Site) (d : ℕ) (σ : Ω) : ℝ :=
  ∑ y ∈ cell (origin p) d x, P.E d x y * Q y σ

theorem read_one (x : Site) (σ : Ω) : P.read Q x 1 σ = Q x σ := by
  simp only [read, P.unit_kernel, ite_mul, one_mul, zero_mul, sum_ite_eq,
    ite_eq_left (mem_cell_self _ le_rfl _)]

theorem read_layer {m : Fin M.B} {x : Site} (hx : x ∈ M.S m) (σ : Ω) :
    P.read Q x (M.d m) σ = P.projected Q x σ :=
  ((P.low _ (M.side_pos m)).toLocal.sum_cell (M.full m x hx) (fun y => Q y σ)).trans
    (P.projected_part Q (i := some m) hx σ).symm

def slice (y : M.Position T l) (e : Fin f) (n : ℕ) (σ : Ω) : ℝ :=
  ∑ x ∈ cell (origin p) (M.scale T l e n) (y.val e), P.step T l e n (y.val e) x * Q x σ

theorem next_eq (y : M.Position T l) (e : Fin f) (n : ℕ) (σ : Ω) :
    P.slice Q y e (n+1) σ =
      P.read Q (y.val e) (2^n) σ - P.read Q (y.val e) (2^(n+1)) σ := by
  simp only [slice, Mesh.scale, step, read, sub_mul, sum_sub_distrib, pow_succ]
  rw [(P.low _ (Nat.one_le_pow n 2 (by decide))).toLocal.sum_cell
    (cell_subset_mul (origin p) _ (by decide : 1 ≤ 2) _) (fun x => Q x σ)]

theorem sum_slice (y : M.Position T l) :
    combine (M.choices T l) (fun _ _ => 1) (P.slice Q y) = residual Q (P.projected Q) T y.val := by
  funext e σ
  let X := (range (M.depth T l e)).image Nat.succ
  have h₀ : 0 ∉ X := by simp [X]
  have hs : ∑ n ∈ X, P.slice Q y e n σ =
      Q (y.val e) σ - P.read Q (y.val e) (M.initial T l e) σ := by
    unfold X
    rw [sum_image (Nat.succ_injective.injOn)]
    simp_rw [P.next_eq]
    rw [sum_range_sub' (fun n => P.read Q (y.val e) (2^n) σ), pow_zero, P.read_one,
      M.depth_eq]
  simp only [combine, one_mul, Mesh.choices, residual, Terminal.assigned]
  by_cases ht : e ∈ T
  · rw [ite_eq_left ht, sum_insert h₀, hs, ite_eq_left ht]
    change P.read Q (y.val e) (M.initial T l e) σ + _ = _
    simp
  · have hy := Fintype.mem_piFinset.mp y.property e
    rw [Mesh.region, ite_eq_right ht] at hy
    rw [ite_eq_right ht, hs, Mesh.initial, ite_eq_right ht, ite_eq_right ht, P.read_layer Q hy]
    rfl

theorem expansion (y : M.Position T l) (σ : SpinConfiguration N) :
    fine (state ν.toMeasure) (signalAt i j ν R) (P.projected (signalAt i j ν R)) T y.val σ =
      ∑ z : M.Choice T l, (P.band T l z).table i j ν y σ := by
  let Q := signalAt i j ν R
  have hb (e) (n) : Bounded (P.slice Q y e n) :=
    Bounded.sum _ fun x => (signal_bound i j ν R x).const_mul _
  rw [fine, ← P.sum_slice _ y, appell_sum _ _ expectation_state (Mirror.state_one ν) hb]
  simp only [prod_const_one, one_mul, Band.table_eq]
  exact (sum_coe_sort (Fintype.piFinset (M.choices T l))
    (fun z => Tensor.appell (state ν.toMeasure) (fun e => P.slice Q y e (z e)) id σ)).symm

end Basis

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
