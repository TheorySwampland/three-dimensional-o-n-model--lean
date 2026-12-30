module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Endpoint

/-! Lift the span of a fixed subspace from the residue field.
Each correction raises the power of the nilpotent ideal by one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Spin

open Finset

variable {J I K : Type} [CommRing J] [Algebra ℝ J] [Fintype I] [Fintype K]
    (ρ : J →ₐ[ℝ] ℝ) {N : ℕ} (hn : (RingHom.ker ρ.toRingHom)^N = ⊥)

include hn

theorem fixed_span {Z : Matrix I I J} {E : Matrix I K J} {x : I → J}
    (he : Z*E = E) (hc : ∀ j, ∃ c : K → ℝ, ∀ i, ρ (Z i j) = ∑ k, c k * ρ (E i k))
    (hx : Z.mulVec x = x) : ∃ u, x = E.mulVec u := by
  choose c h using hc
  let C : Matrix K I J := Matrix.of fun k j => algebraMap ℝ J (c j k)
  let A := Z - E*C
  let m := RingHom.ker ρ.toRingHom
  have ha (i j) : A i j ∈ m := by
    change ρ (Z i j - (E*C) i j) = 0
    rw [map_sub,Matrix.mul_apply,map_sum,h,sub_eq_zero]
    refine sum_congr rfl fun k _ => ?_
    rw [map_mul,show ρ (C k j) = c j k from ρ.commutes _,mul_comm]
  have hs (n : ℕ) : ∃ u : K → J, ∀ i, (x - E.mulVec u) i ∈ m^n := by
    induction n with
    | zero =>
      rw [pow_zero,Ideal.one_eq_top]
      exact ⟨0,fun _ => Submodule.mem_top⟩
    | succ n ih =>
      obtain ⟨u,hu⟩ := ih
      let r := x-E.mulVec u
      have hr : Z.mulVec r = r := by
        dsimp only [r]
        rw [Matrix.mulVec_sub,hx,Matrix.mulVec_mulVec,he]
      have hh : x - E.mulVec (u+C.mulVec r) = A.mulVec r := by
        dsimp only [A]
        rw [Matrix.sub_mulVec,hr,← Matrix.mulVec_mulVec,Matrix.mulVec_add,← sub_sub]
      refine ⟨u+C.mulVec r,fun i => ?_⟩
      rw [hh,pow_succ']
      exact Submodule.sum_mem _ fun j _ => Ideal.mul_mem_mul (ha i j) (hu j)
  obtain ⟨u,hu⟩ := hs N
  refine ⟨u,sub_eq_zero.mp (funext fun i => ?_)⟩
  have hi := hu i
  rwa [show m^N = ⊥ from hn,Ideal.mem_bot] at hi

theorem fixed_zero {Z : Matrix I I J} {x : I → J} (hz : ∀ i j, ρ (Z i j) = 0)
    (hx : Z.mulVec x = x) : x = 0 := by
  obtain ⟨u,hu⟩ := fixed_span ρ hn (E := (0 : Matrix I Empty J)) (Matrix.mul_zero Z)
    (fun j => ⟨0,fun i => by simp [hz]⟩) hx
  rwa [Matrix.zero_mulVec] at hu

theorem unit_entry {x : I → J} (h : ∑ i, ρ (x i) * ρ (x i) = 1) :
    ∃ i, IsUnit (x i) := by
  by_contra! h₀
  have hz (i : I) : ρ (x i) = 0 := by
    by_contra hu
    exact h₀ i (unit_of_residue ρ hn hu)
  simp [hz] at h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Spin
end
