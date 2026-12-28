module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.CubeLaw

/-! # The normalized velocity under a signed coordinate permutation -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

open QFTInfra.Foundation Matrix

namespace Cube

variable (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)

theorem velocity (k : ℝ) (b : Posterior.Axis) (x : Point 2) :
    Chain.sign π s b • Window.velocity k (Chain.relabel π b) (turn (frame π s) x) =
      turn (frame π s) (Window.velocity k b x) := by
  let Q := cubeMatrix π s
  let p := Chain.probe b
  have hQ : Qᵀ * Q = 1 := Chain.cube_ortho π s
  have he : k • (Chain.turn Q p).1 + (Q *ᵥ x) ⨯₃ (Chain.turn Q p).2 =
      Q *ᵥ (k • p.1 + x ⨯₃ p.2) := by
    simp only [Chain.turn, map_smul, Chain.ortho_cross hQ, smul_smul, Chain.det_sq hQ,
      one_smul, mulVec_add, mulVec_smul]
  dsimp only [Q, p] at he
  rw [Chain.turn_probe] at he
  simp only [Prod.smul_fst, Prod.smul_snd, map_smul] at he
  rw [frame_apply, frame_apply, Window.velocity, Window.velocity, smul_neg, smul_add,
    smul_comm (Chain.sign π s b) k, mulVec_neg, he]

theorem remove_frame (g h : SpinGroup 3) (x : Point 2) :
    turn (g * h)⁻¹ (turn g x) = turn h⁻¹ x := by
  rw [_root_.mul_inv_rev, turn_mul, turn_inv]

theorem profile (W : Window) (k : ℝ) (b : Option Posterior.Axis) (g : SpinGroup 3)
    (x : Point 2) :
    W.profile k b g x = b.elim 1 (Chain.sign π s) *
      W.profile k (b.map (Chain.relabel π)) (frame π s * g) (turn (frame π s) x) := by
  cases b with
  | none => simp only [Option.elim_none, Option.map_none, Window.profile, remove_frame, one_mul]
  | some b =>
    simp only [Option.elim_some, Option.map_some, Window.profile, remove_frame]
    rw [← smul_eq_mul, ← map_smul, ← turn_smul, velocity, remove_frame]

theorem weight (W : Window) (ν : Law) (k ℓ : ℝ) (g : SpinGroup 3) (a : ℝ)
    (z : Point 2) (b : Option Posterior.Axis) (x : Site) :
    W.weight ν k ℓ g a z b x = b.elim 1 (Chain.sign π s) *
      W.weight ν k ℓ (frame π s * g) a (turn (frame π s) z)
        (b.map (Chain.relabel π)) (signedPermutation π (direction ∘ s) x) := by
  rw [Window.weight, Window.weight, mul_left_comm (b.elim 1 (Chain.sign π s)),
    ← integral_const_mul (b.elim 1 (Chain.sign π s))]
  congr 1
  conv_rhs => rw [← (point_preserving π s).integral_comp']
  refine integral_congr_ae (.of_forall fun t => ?_)
  dsimp only
  rw [profile π s W, turn_smul, turn_sub, turn_add, frame_embed]
  rfl

theorem channel (W : Window) (ν : Law) (r : ℕ) (k ℓ : ℝ) (g : SpinGroup 3)
    (a : ℝ) (z : Point 2) (b : Option Posterior.Axis) (j : Fin 2) (σ : SpinConfiguration 2) :
    W.channel ν r k ℓ g a z b j (spin π s σ) = b.elim 1 (Chain.sign π s) *
      W.channel ν r k ℓ (frame π s * g) a (turn (frame π s) z)
        (b.map (Chain.relabel π)) j σ := by
  have hs := OrderedPhase.Wall.signedPermutation_stable π _ (direction_unit s) r
  rw [Window.channel, Window.channel, Signal.field, Signal.field, Finset.mul_sum]
  refine Finset.sum_bij' (fun x _ => sites π s x) (fun x _ => (sites π s).symm x)
    (fun x hx => signedPermutation_mem_box π s hx) ?_
    (fun x _ => (sites π s).symm_apply_apply x) (fun x _ => (sites π s).apply_symm_apply x) ?_
  · intro x hx
    apply (hs _).mp
    change sites π s ((sites π s).symm x) ∈ box r
    rwa [(sites π s).apply_symm_apply]
  · intro x _
    rw [weight π s W, mul_assoc]
    rfl

end Cube

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid
end
