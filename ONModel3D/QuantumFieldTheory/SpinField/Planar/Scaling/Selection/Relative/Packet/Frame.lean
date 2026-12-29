module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Estimate
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Nat.Find

/-! A single finite box carries a linear correction for every
finite collection of energy readings on cylinder tests. The proof
only uses finite dimensionality of their joint image. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet

open Reference Meet.Reading Meet.Reading.Orbit Module
open LocalTest (regular)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}
    {n m : ℕ} {x y : regular hk}

theorem Localized.mono (hx : Localized n x) (hm : n ≤ m) : Localized m x :=
  (congrArg ((source hk).localize (cubes.box m)) hx).symm.trans
    (((source hk).localize_large (cubes.increase hm) x.val).trans hx)

theorem Localized.sub (hx : Localized n x) (hy : Localized n y) : Localized n (x-y) := by
  unfold Localized at *
  rw [Submodule.coe_sub,map_sub,hx,hy]

def cylinder (hk : K.push q = q) (n : ℕ) : Submodule ℝ (regular hk) where
  carrier := {x | Localized n x}
  zero_mem' := by change Localized n (0 : regular hk); rw [Localized,Submodule.coe_zero,map_zero]
  add_mem' := by
    intro f g hf hg
    change Localized n (f+g)
    rw [Localized,Submodule.coe_add,map_add,show _ = f.val from hf,show _ = g.val from hg]
  smul_mem' := by
    intro a f hf
    change Localized n (a • f)
    rw [Localized,Submodule.coe_smul_of_tower,map_smul,show _ = f.val from hf]

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

theorem frame (J : regular hk →ₗ[ℝ] V) :
    ∃ (R : ℕ) (B : V →ₗ[ℝ] regular hk), (∀ v, Localized R (B v)) ∧
      ∀ n x, Localized n x → J (B (J x)) = J x := by
  let F (n) := J.comp (cylinder hk n).subtype
  let W (n) := LinearMap.range (F n)
  have hm : Monotone W := by
    intro n m h
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨x.val,(show Localized n x.val from x.property).mono h⟩,rfl⟩
  let d n := finrank ℝ V - finrank ℝ (W n)
  have h : ∃ k, ∃ n, d n = k := ⟨_,0,rfl⟩
  obtain ⟨R,hR⟩ := Nat.find_spec h
  have ht (n) : W n ≤ W R := by
    have hl : d R ≤ d (R+n) := hR.le.trans (Nat.find_min' h ⟨_,rfl⟩)
    have hu := (W (R+n)).finrank_le
    have hd : finrank ℝ (W (R+n)) ≤ finrank ℝ (W R) := by unfold d at hl; omega
    exact (hm (Nat.le_add_left n R)).trans
      (Submodule.eq_of_le_of_finrank_le (hm (Nat.le_add_right R n)) hd).symm.le
  obtain ⟨L,hL⟩ := (F R).rangeRestrict.exists_rightInverse_of_surjective
    (F R).range_rangeRestrict
  obtain ⟨B,hB⟩ := LinearMap.exists_extend (p := (F R).range) (V' := ↥(cylinder hk R)) L
  refine ⟨R,(cylinder hk R).subtype.comp B,fun v => (B v).property,fun n x hx => ?_⟩
  let z : W R := ⟨J x,ht n (show J x ∈ W n from ⟨⟨x,hx⟩,rfl⟩)⟩
  have he : B (J x) = L z := DFunLike.congr_fun hB z
  change F R (B (J x)) = J x
  rw [he]
  exact congrArg Subtype.val (DFunLike.congr_fun hL z)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet
end
