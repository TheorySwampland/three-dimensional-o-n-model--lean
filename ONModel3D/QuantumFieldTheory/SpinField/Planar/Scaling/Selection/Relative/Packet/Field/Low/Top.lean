module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Basis

/-! Projection onto the critical coordinates is surjective. A
single inner table suffices for any prescribed vector, before
the constant and the non-invariant directions are removed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low.Observation

open Critical Reference Meet.Reading Filter
open Uniqueness.Rank.Radial.Wall.Read (space)
open Recovery.Letter.Restart.Symmetry (Group3)
open Annulus.Symmetry (fixed action)
open LocalTest (regular)
open scoped RealInnerProductSpace Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d : ℝ} {m : ℕ} {v : Model Q Δ m A}
    {w : space Q Δ} (a : Observation v d w)

open Annulus.Symmetry (fixedEigen mem_eigen)
open Meet.Restart.Layer (supported_regular)
open Orbit (source)

variable {ι : Type} [Fintype ι] {y : ι → space Q Δ} (b : ∀ i, Observation v 3 (y i))

theorem onto (hi : Inner v) (hy : ∀ i, y i ∈ fixedEigen v.system v.orthogonal 3)
    (ho : Orthonormal ℝ y) :
    Function.Surjective (LinearMap.pi fun i => (b i).column) := by
  intro z
  let Z := ∑ i, z i • y i
  have h (i) : y i ∈ band Q Δ := (mem_eigen.mp (hy i).1).band
  have hZ : Z ∈ band Q Δ := Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h i)
  obtain ⟨n,f,hf⟩ := hi Z hZ
  let x : regular v.fixed := ⟨_,supported_regular v.fixed (N := n+1)
    ((source v.fixed).localize_expand (T := box n) (Finset.Subset.refl _) f)⟩
  have hx : x.val = (Hilbert.tests v.q).expand (box n) f := rfl
  refine ⟨((Model.ball n).val^(3:ℝ))⁻¹ • v.U.C v.estimates x,funext fun i => ?_⟩
  have hz := (band Q Δ).inner_left_of_mem_orthogonal (h i) hf
  rw [inner_sub_left,sub_eq_zero] at hz
  rw [LinearMap.pi_apply,map_smul,smul_eq_mul,column,LinearMap.comp_apply,
    (b i).retract (hy i).2 (by norm_num),(b i).local_read hx,hz,
    inv_mul_cancel_left₀ (Real.rpow_pos_of_pos (Model.ball n).property 3).ne']
  simp [Z,sum_inner,real_inner_smul_left,orthonormal_iff_ite.mp ho]

theorem vanish {n : ℕ} {f : (↥(box n) → A) → ℝ} {x : v.U.Sym v.fixed}
    (hx : (v.U.I v.fixed x).val = (Hilbert.tests v.q).expand (box n) f)
    (hz : a.column x = 0) : ⟪(v.cylinder f).read v.system,w⟫ = 0 := by
  rw [column,LinearMap.comp_apply,a.local_read hx] at hz
  exact (mul_eq_zero.mp hz).resolve_left (Real.rpow_pos_of_pos (Model.ball n).property d).ne'

variable {κ : Type} [Fintype κ]
    {q : κ → ℝ} {z : κ → space Q Δ} (c : ∀ i, Observation v (q i) (z i))

theorem remainder (h : ∀ p ∈ fixed v.system v.orthogonal, (∀ i, ⟪p,y i⟫ = 0) →
    (∀ i, ⟪p,z i⟫ = 0) → p ∈ (band Q Δ)ᗮ) :
    high v.U v.estimates (LinearMap.pi fun i => (b i).column)
      (V := fun _ : κ => ℝ) (fun j => (c j).column) ⊆ v.remainder := by
  rintro x ⟨he,hx⟩
  let X := v.U.C v.estimates x
  have hh : v.U.I v.fixed X = x := he
  refine ⟨hh ▸ X.property,fun n f hf => ?_⟩
  have hf' : (v.U.I v.fixed X).val = (Hilbert.tests v.q).expand (box n) f := hh.symm ▸ hf
  refine h _ (invariant v f hf') (fun i => (b i).vanish hf' ?_)
    (fun i => (c i).vanish hf' ?_)
  · exact congrFun (congrArg Prod.fst hx) i
  exact congrFun (congrArg Prod.snd hx) i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low.Observation
end
