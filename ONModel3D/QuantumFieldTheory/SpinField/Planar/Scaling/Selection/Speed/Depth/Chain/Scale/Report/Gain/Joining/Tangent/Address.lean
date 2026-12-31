module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Mixture
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Translation

/-! Distinct leaf addresses in the iterated first variation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Response

open Reference MeasureTheory Stress QFTInfra.Foundation
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Letter.Packet Letter.Packet.Field Letter.Packet.Field.Mixture
open Meet.Restart.Tagged.Omit (Influence)
open scoped Classical

variable {A : Type} [Fintype A] {μ : FieldLaw 2} {m p r : ℕ}
    {Δ a κ : ℝ} {φ : Group3 →* Equiv.Perm A} {K : Channel (width m) A}
    {W : Reader A} {V : Field 2 → A → ℝ}

open Stress.Fixed.Construction.Mesh.Root.Block (mem_tile)
open Recovery.Layer.Band.Tree (child_mem)

private theorem distinct (hc : Meet.Mixing.Interior K) {I : Type} {u : I → Site}
    (hu : Function.Injective u) :
    Function.Injective (fun z : I × ↥K.cell => width m • u z.1 + z.2.val) := by
  rintro ⟨i,j⟩ ⟨v,w⟩ he
  have hi := mem_tile.mp (child_mem m (u i) (Meet.Terminal.cell hc j))
  have he' : Recovery.Layer.Band.Tree.child m (u i) (Meet.Terminal.cell hc j) =
      Recovery.Layer.Band.Tree.child m (u v) (Meet.Terminal.cell hc w) := he
  rw [he'] at hi
  have hv := mem_tile.mp (child_mem m (u v) (Meet.Terminal.cell hc w))
  obtain rfl : i = v := hu (hi.symm.trans hv)
  exact Prod.ext rfl (Subtype.ext (add_left_cancel he'))

private theorem at_zero (ω : Field 2) : Meet.Restart.shift 0 ω = ω := by
  apply ContinuousLinearMap.ext
  intro f
  change ω (Reference.translate 0 f) = ω f
  refine congrArg ω (SchwartzMap.ext fun x => ?_)
  simp [Reference.translate,SchwartzMap.compSubConstCLM_apply]
  exact congrArg f (sub_zero x)

theorem address (hc : Meet.Mixing.Interior K) (hk : Influence K κ) (hκ : 0 ≤ κ)
    (h : Contraction μ a φ (G Δ K W)) (n : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (u : I → Site), Function.Injective u ∧
      (Fintype.card I:ℝ) ≤ ((width m:ℝ)^3)^n ∧
      ∀ V, Tangent μ a φ V → ∀ ω, Variation (((G Δ K W)^n) V) ω ≤
        κ^n * ∑ i, Variation V (Meet.Restart.shift (u i) ((Sensor.D Δ m)^[n] ω)) := by
  induction n with
  | zero =>
    refine ⟨Unit,inferInstance,fun _ => 0,Function.injective_of_subsingleton _,by simp,?_⟩
    intro V hv ω
    simp [at_zero]
  | succ n ih =>
    obtain ⟨I,_,u,hu,hi,hv⟩ := ih
    refine ⟨I × ↥K.cell,inferInstance,_,distinct hc hu,?_,?_⟩
    · rw [Fintype.card_prod,Nat.cast_mul,pow_succ]
      exact mul_le_mul hi (volume hc) (by positivity) (by positivity)
    intro V hV ω
    rw [pow_succ,mul_apply_eq_comp,pow_succ,Fintype.sum_prod_type,mul_assoc,Finset.mul_sum _ _ κ]
    refine (hv _ (h.update V hV) ω).trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => ?_) (pow_nonneg hκ _))
    refine (variation_bound Δ K W V hκ hk hV.centered _).trans ?_
    simp only [child,Meet.Restart.shift,Sensor.commute,Reference.translate_add,
      Function.iterate_succ_apply']
    exact le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Response
end
