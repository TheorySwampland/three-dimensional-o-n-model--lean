module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Conjugate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Recover.Pullback

/-! On the finite plane both actions use common local coordinates. Their
compressions and products are computed in the global coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer

open Filter Matrix Loop.Time.Light
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} {I J K : ι → Type*}
    [∀ i, Fintype (I i)] [∀ i, Fintype (J i)] [∀ i, Fintype (K i)]
    [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (J i)] [∀ i, DecidableEq (K i)]
    {ρ : ∀ i, Matrix (I i × J i) (I i × J i) ℝ}
    {W : ∀ i, Matrix (I i × J i) (K i) ℝ}
    {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]
    {U : Ultrafilter ι} {D : Ultra.Flow E}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {A B : VonNeumannAlgebra H}

theorem of_chart (hw : ∀ i, ρ i = W i * (W i)ᵀ) (hr : ∀ i, (W i * (W i)ᵀ).trace = 1)
    (c : Wave.Chart U (Wave.Family I J K) E) (V : H →ₗᵢ[ℂ] D.regular U)
    (hv : c.unitary (Ultra.vector U (Wave.vacuum W hr)) = (V Ω).val)
    {n : ℕ} {L : ℝ}
    (X : ∀ i, Fin n → Matrix (I i) (I i) ℝ)
    (Y : ∀ i, Fin n → Matrix (J i) (J i) ℝ)
    (hX : ∀ i j, ‖(X i j).map Complex.ofReal‖ ≤ L)
    (hY : ∀ i j, ‖(Y i j).map Complex.ofReal‖ ≤ L)
    (h : ∀ j,
      let S := c.lift (Wave.westSeq J K (fun i => (X i j).map Complex.ofReal) (fun i => hX i j))
      let T := c.lift (Wave.eastSeq I K (fun i => (Y i j).map Complex.ofReal) (fun i => hY i j))
      Recover.pullback V (D.compress U S) ∈ A ∧
        ∃ b ∈ B, (∀ x, D.compress U T (V x) = V (b x)) ∧ D.Local U S T) :
    Nonempty (Record U ρ Ω A B X Y (Ultra.Space U (Wave.Family I J K))) := by
  let S j := Wave.westSeq J K (fun i => (X i j).map Complex.ofReal) (fun i => hX i j)
  let T j := Wave.eastSeq I K (fun i => (Y i j).map Complex.ofReal) (fun i => hY i j)
  let ω := Ultra.vector U (Wave.vacuum W hr)
  let a j := Recover.pullback V (D.compress U (c.lift (S j)))
  choose b hb h₂ hl using fun j => (h j).2
  have hm := Wave.rep_vacuum U W hr
  refine of_action hw (Wave.Rep U) (fun _ _ _ _ hu hu' => hu.gram hu')
    ((project V).comp c.unitary.toLinearIsometry.toContinuousLinearMap)
    ?_ ω hm ?_ a b (fun j => (h j).1) hb
    (fun j => star (Ultra.operator U (S j)) ω) (fun j => star (Ultra.operator U (T j)) ω)
    (fun j => Ultra.operator U (S j) (Ultra.operator U (T j) ω)) ?_ ?_ ?_ ?_ ?_ ?_
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact (mul_le_of_le_one_right (norm_nonneg (project V))
      c.unitary.toLinearIsometry.norm_toContinuousLinearMap_le).trans (norm_project V)
  · intro z
    change inner ℂ ω z = inner ℂ Ω (project V (c.unitary z))
    rw [← project_inner, ← hv, LinearIsometryEquiv.inner_map_map]
  · exact fun j => hm.star_west _ (fun i => hX i j)
  · exact fun j => hm.star_east _ (fun i => hY i j)
  · exact fun j => (hm.east _ (fun i => hY i j)).west _ (fun i => hX i j)
  · intro j
    change project V (c.unitary (star (Ultra.operator U (S j)) ω)) = _
    rw [← c.star_operator_lift, show c.unitary ω = _ from hv]
    exact read_star V (a := a j) (fun _ => rfl) Ω
  · intro j
    change project V (c.unitary (star (Ultra.operator U (T j)) ω)) = _
    rw [← c.star_operator_lift, show c.unitary ω = _ from hv]
    exact project_star V (h₂ j) Ω
  · intro j
    change project V (c.unitary (Ultra.operator U (S j) (Ultra.operator U (T j) ω))) = _
    rw [← c.operator_lift, ← c.operator_lift, show c.unitary ω = _ from hv]
    exact read_product V (hl j) (a := a j) (fun _ => rfl) (h₂ j) Ω

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer
end
