module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Symmetry

/-! Reorientation of the actual continuum design. Both the test
coordinates and the six velocity slots rotate with the public frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open QFTInfra.Foundation Fixed.Construction Fixed.Construction.Mesh
open Fixed.Construction.Response.Root (Weight)
open Fixed.Construction.Posterior
open Fixed StatisticalMechanics.PhaseDiagram
open Critical.Interaction (Scales Reconstructs)
open QFTInfra.WightmanAxiom (JointDistribution)

namespace Sensor
open Matrix

variable (W : Grid.Window) (H : Grid.Marks) (k : ℕ) (hk : 1 ≤ (k:ℝ))
    (M Δ : ℝ) (a : Spacing) (x : Point 2)
    (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) (Q : Tensor) (hQ : Qᵀ * Q = 1)
    (he : cubeMatrix π s = Q)

include hQ he in
private theorem rotate_position (g : SpinGroup 3) (i : Site) (y : Point 2) :
    Grid.turn (Grid.Cube.frame π s)
      (Qᵀ *ᵥ (y-x) + x - position k a x g i) =
        y - position k a x (Grid.Cube.frame π s * g) i := by
  rw [position,position,Grid.turn_mul]
  have hu (z : Point 2) : Qᵀ *ᵥ (y-x) + x - (x+z) = Qᵀ *ᵥ (y-x)-z := by abel
  rw [hu,Grid.turn_sub,Grid.turn_smul,Grid.Cube.frame_apply,he,mulVec_mulVec,
    mul_eq_one_comm.mp hQ,one_mulVec]
  abel

include hQ he in
theorem rotate_sample (g : SpinGroup 3) (i : Site) (u : ℝ) (b : Option Axis) (y : Point 2) :
    sample W k hk g u b Δ a (position k a x g i) (Qᵀ *ᵥ (y-x) + x) =
      b.elim 1 (Chain.sign π s) *
        sample W k hk (Grid.Cube.frame π s * g) u (b.map (Chain.relabel π)) Δ a
          (position k a x (Grid.Cube.frame π s * g) i) y := by
  rw [sample_apply,sample_apply,raw,raw,Grid.Cube.profile π s W,
    Grid.turn_smul,Grid.turn_smul,rotate_position k a x π s Q hQ he]
  ring

include he in
theorem rotate_eval (g : SpinGroup 3) (i : Site) (u : ℝ) (b : Option Axis)
    (j : Fin 2) (ω : Field 2) :
    motion x Q hQ ω (componentTest j (sample W k hk g u b Δ a (position k a x g i))) =
      b.elim 1 (Chain.sign π s) * ω (componentTest j
        (sample W k hk (Grid.Cube.frame π s * g) u (b.map (Chain.relabel π)) Δ a
          (position k a x (Grid.Cube.frame π s * g) i))) := by
  rw [← smul_eq_mul,← map_smul]
  refine congrArg ω ?_
  apply SchwartzMap.ext
  intro y
  erw [pull_apply]
  change sample W k hk g u b Δ a (position k a x g i) (Qᵀ *ᵥ (y-x) + x) •
      EuclideanSpace.single j (1:ℝ) =
    b.elim 1 (Chain.sign π s) •
      (sample W k hk (Grid.Cube.frame π s * g) u (b.map (Chain.relabel π)) Δ a
        (position k a x (Grid.Cube.frame π s * g) i) y • EuclideanSpace.single j (1:ℝ))
  rw [rotate_sample W k hk Δ a x π s Q hQ he,mul_smul]

include he in
theorem turned (t : Grid.Net.Public H) :
    Table.Turned (motion x Q hQ) π s (table W H k hk M Δ a x t)
      (table W H k hk M Δ a x (Grid.Cube.act π s H t)) where
  root := rfl
  pos i := Grid.Cube.frame_apply π s (Grid.turn t.2.1 (Grid.Net.relative k i))
  signal i j ω := by
    have ht := rotate_eval W k hk Δ a x π s Q hQ he t.2.1 i
      (H.height t.2.2 i) none j ω
    rw [Option.elim_none,one_mul] at ht
    exact ht
  velocity i b j ω := rotate_eval W k hk Δ a x π s Q hQ he t.2.1 i
    (H.height t.2.2 i) (some b) j ω

theorem covariant : Covariant (Grid.Net.law H).toMeasure (table W H k hk M Δ a x) x := by
  intro i b
  refine ⟨Grid.Cube.act (perm i) (flips i b) H, Grid.Cube.preserving _ _ H, ?_⟩
  exact Eventually.of_forall (turned W H k hk M Δ a x _ _ _ (frame_orthogonal i b)
    (cube_frame i b))

end Sensor

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
