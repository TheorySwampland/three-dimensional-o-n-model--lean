module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Matrix.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Local

/-! Represent every bounded product test using the thermal digit vacuum
and the two projected adjoint vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Enlarge

open Filter Matrix Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Contact.Outer
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped Matrix.Norms.L2Operator

variable (β : ℕ → Length.Band)
variable {U : Ultrafilter Index} {D : Ultra.Flow Wave.Layer}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {A B : VonNeumannAlgebra H}

/-- Vacuum matrix elements of the product suffice to control all
bounded sums of left and right matrix tests. -/
theorem vacuum (P Q : Light.Patch)
    (h : ∀ᶠ p : Index in U, P p.1 p.2.1 ∪ Q p.1 p.2.1 ⊆ Equator.Plane.layer p.2.1)
    (V : H →ₗᵢ[ℂ] D.regular U) (hv : Ultra.vector U (Surface.state β) = (V Ω).val)
    (hA : ∀ X, Wave.On U P X → Recover.pullback V (D.compress U X) ∈ A)
    (hB : ∀ Y, Wave.On U Q Y → ∃ b ∈ B, ∀ x, D.compress U Y (V x) = V (b x))
    (hl : ∀ X Y, Wave.On U P X → Wave.On U Q Y → ∀ x : H,
      inner ℂ (V x).val (Ultra.operator U X (Ultra.operator U Y (V Ω).val)) =
        inner ℂ (V x) (D.compress U X (D.compress U Y (V Ω)))) :
    Products U (Surface.Patch.joint β P Q) (resolvent Ω A B) := by
  have hΩ : ‖Ω‖ = 1 := by
    rw [← V.norm_map]
    change ‖(V Ω).val‖ = 1
    rw [← hv, Surface.norm_state]
  refine Products.of_record (E := fun _ => Ultra.Space U
    (Wave.Family P.space (P.remove Q).space (P.extra Q))) hΩ ?_
  intro U' hu n L _ X Y hX hY
  have heq : U' = U := Ultrafilter.eq_of_le hu
  subst U'
  have hx i j := (Wave.norm_complex_le (X i j)).trans (hX i j)
  have hy i j := (Wave.norm_complex_le (Y i j)).trans (hY i j)
  let c := Wave.coords P Q h
  let S j := Wave.westSeq (P.remove Q).space (P.extra Q)
    (fun i => (X i j).map Complex.ofReal) (fun i => hx i j)
  let T j := Wave.eastSeq P.space (P.extra Q)
    (fun i => (Y i j).map Complex.ofReal) (fun i => hy i j)
  let ω := Ultra.vector U (Wave.vacuum (Surface.Patch.array β P Q) (Surface.Patch.array_trace β P Q))
  have hv' : c.unitary ω = (V Ω).val := (Surface.Patch.coords_vacuum β P Q h).trans hv
  let a j := Recover.pullback V (D.compress U (c.lift (S j)))
  have hw (j : Fin n) : Wave.On U P (c.lift (S j)) :=
    Wave.on_west P Q h (fun i => (X i j).map Complex.ofReal) (fun i => hx i j)
  have he (j : Fin n) : Wave.On U Q (c.lift (T j)) :=
    (Wave.on_east P Q h (fun i => (Y i j).map Complex.ofReal) (fun i => hy i j)).remove
      (h.mono fun _ hp => Equator.Plane.block_mono le_rfl (Finset.subset_union_right.trans hp))
  choose b hb hbV using fun j => hB _ (he j)
  have hm := Wave.rep_vacuum U (Surface.Patch.array β P Q) (Surface.Patch.array_trace β P Q)
  refine of_action (Surface.Patch.joint_eq_array β P Q) (Wave.Rep U) (fun _ _ _ _ hu hu' => hu.gram hu')
    ((project V).comp c.unitary.toLinearIsometry.toContinuousLinearMap)
    ?_ ω hm ?_ a b (fun j => hA _ (hw j)) hb
    (fun j => star (Ultra.operator U (S j)) ω) (fun j => star (Ultra.operator U (T j)) ω)
    (fun j => Ultra.operator U (S j) (Ultra.operator U (T j) ω)) ?_ ?_ ?_ ?_ ?_ ?_
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact (mul_le_of_le_one_right (norm_nonneg (project V))
      c.unitary.toLinearIsometry.norm_toContinuousLinearMap_le).trans (norm_project V)
  · intro z
    change inner ℂ ω z = inner ℂ Ω (project V (c.unitary z))
    rw [← project_inner, ← hv', LinearIsometryEquiv.inner_map_map]
  · exact fun j => hm.star_west _ (fun i => hx i j)
  · exact fun j => hm.star_east _ (fun i => hy i j)
  · exact fun j => (hm.east _ (fun i => hy i j)).west _ (fun i => hx i j)
  · intro j
    change project V (c.unitary (star (Ultra.operator U (S j)) ω)) = _
    rw [← c.star_operator_lift, hv']
    exact read_star V (a := a j) (fun _ => rfl) Ω
  · intro j
    change project V (c.unitary (star (Ultra.operator U (T j)) ω)) = _
    rw [← c.star_operator_lift, hv']
    exact project_star V (hbV j) Ω
  · intro j
    change project V (c.unitary (Ultra.operator U (S j) (Ultra.operator U (T j) ω))) = _
    rw [← c.operator_lift, ← c.operator_lift, hv']
    apply ext_inner_left ℂ
    intro x
    change _ = inner ℂ x (Recover.pullback V (D.compress U (c.lift (S j))) (b j Ω))
    rw [← project_inner, hl _ _ (hw j) (he j) x, hbV j Ω, Recover.pullback_inner]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Enlarge
end
