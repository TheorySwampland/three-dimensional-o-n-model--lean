module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Ultra.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Align.Polar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Ultra.Span
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Tactic.Linarith

/-! An exterior contraction is implemented at a fixed vector by
finite contractions, up to a fixed scalar. Two unitary actions
and the identity suffice. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Lift

open Filter Strong Equator.Loop.Time.Light

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)] {U : Ultrafilter ι}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : H →ₗᵢ[ℂ] Ultra.Space U E} {A : VonNeumannAlgebra H}
    {D : ∀ i, VonNeumannAlgebra (E i)} {Y : H →L[ℂ] H}

attribute [local instance] Align.closed

private theorem pair [Nontrivial H] (hy : Y ∈ A) (hn : ‖Y‖ < 1) :
    ∃ u v : unitary (H →L[ℂ] H), u.val ∈ A ∧ v.val ∈ A ∧ u.val + v.val - 1 = Y := by
  let a : A.toStarSubalgebra := ⟨Y,hy⟩
  obtain ⟨u,v,he⟩ := Align.strict_split (show ‖a‖ < 1 from hn) 1
  have hu : u.val.val ∈ unitary (H →L[ℂ] H) :=
    ⟨congrArg Subtype.val u.property.1,congrArg Subtype.val u.property.2⟩
  have hv : v.val.val ∈ unitary (H →L[ℂ] H) :=
    ⟨congrArg Subtype.val v.property.1,congrArg Subtype.val v.property.2⟩
  refine ⟨⟨_,hu⟩,⟨_,hv⟩,u.val.property,v.val.property,?_⟩
  have h : u.val.val + v.val.val = 1 + Y := congrArg Subtype.val he
  exact sub_eq_iff_eq_add.mpr (h.trans (add_comm _ _))

private theorem small {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] (u v w : unitary (G →L[ℂ] G)) :
    ‖(1/3:ℂ) • (u.val + v.val - w.val)‖ ≤ 1 := by
  have hn (a : unitary (G →L[ℂ] G)) : ‖a.val‖ ≤ 1 :=
    a.val.opNorm_le_bound zero_le_one fun x => (Unitary.norm_map a x).trans_le (one_mul _).ge
  rw [norm_smul,norm_div,norm_one]
  have he : ‖(3:ℂ)‖ = 3 := by norm_num
  rw [he]
  linarith only [norm_sub_le (u.val + v.val) w.val,norm_add_le u.val v.val,hn u,hn v,hn w]

theorem contraction [Nontrivial H] {n : ι → ℕ} (hn : Tendsto n U atTop)
    (h : Local J A D) (hy : Y ∈ A) (hY : ‖Y‖ < 1) (x : H) :
    ∃ T : Ultra.operators E, (∀ i, T.val i ∈ D i) ∧ (∀ i, ‖T.val i‖ ≤ 1) ∧
      Ultra.operator U T (J x) = J ((1/3:ℂ) • Y x) := by
  obtain ⟨u,v,hu,hv,he⟩ := pair hy hY
  obtain ⟨p,hp,ep⟩ := h.unitary_action hn hu x
  obtain ⟨q,hq,eq⟩ := h.unitary_action hn hv x
  let r : ∀ i, unitary (E i →L[ℂ] E i) := fun _ => 1
  let T := (1/3:ℂ) • (unitaryFamily p + unitaryFamily q - unitaryFamily r)
  refine ⟨T,fun i => (D i).toStarSubalgebra.smul_mem
    (sub_mem (add_mem (hp i) (hq i)) (one_mem _)) _,fun i => small (p i) (q i) (r i),?_⟩
  have er : familyOperator U (unitaryFamily r) = 1 :=
    Ultra.operator_one U (.of_forall fun _ => rfl)
  change familyOperator U (unitaryFamily p) (J x) = _ at ep
  change familyOperator U (unitaryFamily q) (J x) = _ at eq
  change familyOperator U T (J x) = _
  dsimp only [T]
  rw [map_smul,map_sub,map_add,er,_root_.smul_apply,_root_.sub_apply,_root_.add_apply,
    one_apply_eq_self,ep,eq,← map_add,← map_sub,← he,sub_apply,add_apply,one_apply_eq_self,map_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Lift
