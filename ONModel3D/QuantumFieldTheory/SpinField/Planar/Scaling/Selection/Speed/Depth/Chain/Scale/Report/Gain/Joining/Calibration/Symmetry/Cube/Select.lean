module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Closed

/-! The averaged output has the same contraction price as the
original and is itself exactly fixed for fixed input data. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube

open Network Network.Flow Finset
open Recovery.Letter.Restart.Symmetry (Group3)
open Slot (Mass Room)
open Letter.Period.Magnetic
open Initial.Place (Invariant)
open Gap.Physical (Block)
open Gap.Ready (Solution)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {κ A : Type} [Fintype A] {F : Frame κ} {u γ t C J : ℝ} {η : Wide} {m : ℕ}
    {β : Group3 →* Equiv.Perm A}
    {b : Block F m u t} {h : Room F u η γ} {o : F.Tables}
    {U : A → Mass F u} {K : Reference.Channel (width m) A} {hc : Meet.Mixing.Interior K}

omit [Fintype A] in
theorem fixed_output (P : Children A (Mass F u) m → A → Mass F u)
    {V : Children A (Mass F u) m} (hf : Symmetry.Fixed β action V) (g : Group3) :
    letter β action g (output β action P V) = output β action P V := by
  funext a
  rw [letter_apply,output,map_smul,map_sum,output]
  refine congrArg (_ • ·) (Fintype.sum_equiv (Equiv.mulLeft g).symm _ _ fun i => ?_)
  change action g (action i⁻¹ (P (move β action i V) ((β i).symm (β g a)))) =
    action (g⁻¹ * i)⁻¹ (P (move β action (g⁻¹ * i) V) ((β (g⁻¹ * i)).symm a))
  rw [hf,hf,action,action,inv_inv,push_mul,action,inv_inv,map_mul,map_inv]
  rfl

structure Selected (β : Group3 →* Equiv.Perm A) (y : Solution b h o U hc J C) : Prop where
  correction : ∀ p V, Symmetry.Fixed β action (based p V) → Equivariant β (y.edit.change p V)
  fixed : ∀ V, Symmetry.Fixed β action V → ∀ g, letter β action g (y.output V) = y.output V

theorem select (hi : Invariant F (Flow.value F.cost F.period_pos o η.width))
    (hp : Preserves F (Flow.value F.cost F.period_pos o η.width))
    (hf : Fixed β h o U) (hk : Carrier.Tier.Respects β K)
    (y : Solution b h o U hc J C) :
    ∃ z : Solution b h o U hc J C, Selected β z := by
  obtain ⟨z,he,hz⟩ := plan β action action_norm (equivariant_rule hc hk) (closed b h o hi hp hf) y
  refine ⟨z,hz,fun V hv g => ?_⟩
  rw [he]
  exact fixed_output _ hv g

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube
end
