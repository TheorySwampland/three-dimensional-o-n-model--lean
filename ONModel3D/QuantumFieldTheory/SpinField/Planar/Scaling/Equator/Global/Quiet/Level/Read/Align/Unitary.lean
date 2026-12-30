module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Align.Contraction
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Align.Polar
import Mathlib.Tactic.Linarith

/-! Local state distance controls vector distance after a unitary in
the commutant. An elementary midpoint argument compares the supremum
of the overlap on unitaries to the value on a contraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read

open scoped InnerProductSpace

namespace Align

private theorem strict {A : Type*} [CStarAlgebra A] [Nontrivial A] (L : A → ℝ)
    (hL : ∀ a b, L (a+b) = L a + L b) (h₁ : ∀ u : unitary A, L u ≤ 1)
    {a : A} (ha : ‖a‖ < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : unitary A, L a - ε ≤ L u := by
  let g := fun u : unitary A => L u
  let c := ⨆ u, g u
  have hu (u : unitary A) : g u ≤ c := le_ciSup (f := g)
    ⟨1,by rintro _ ⟨v,rfl⟩; exact h₁ v⟩ _
  have hc : c ≤ c + c - L a := by
    refine ciSup_le fun u => ?_
    obtain ⟨v,w,he⟩ := strict_split ha u
    have h := congrArg L he
    rw [hL,hL] at h
    change g v + g w = g u + L a at h
    linarith only [h,hu v,hu w]
  have h : L a - ε < c := by linarith only [hc,hε]
  obtain ⟨u,hu⟩ := exists_lt_of_lt_ciSup (f := g) h
  exact ⟨u,hu.le⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {x y : H} {ε : ℝ}

attribute [local instance] closed

private theorem lift [Nontrivial H] (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hε : 0 < ε)
    {T : H →L[ℂ] H} (hT : T ∈ M) (hn : ‖T‖ ≤ 1) (ho : 1-2*ε ≤ (⟪x,T y⟫_ℂ).re) :
    ∃ U : unitary (H →L[ℂ] H), U.val ∈ M ∧ 1-4*ε ≤ (⟪x,U.val y⟫_ℂ).re := by
  let L := fun a : M.toStarSubalgebra => (⟪x,a.val y⟫_ℂ).re
  have hL (a b : M.toStarSubalgebra) : L (a+b) = L a + L b := by
    change (⟪x,a.val y + b.val y⟫_ℂ).re = _
    rw [inner_add_right,Complex.add_re]
  have h₁ (u : unitary M.toStarSubalgebra) : L u ≤ 1 := by
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [hx,one_mul]
    exact (u.val.val.le_opNorm y).trans (by
      change ‖(u : M.toStarSubalgebra)‖ * ‖y‖ ≤ 1
      rw [CStarRing.norm_coe_unitary,hy,one_mul])
  let t := (1+ε)⁻¹
  let a : M.toStarSubalgebra := ⟨(t:ℂ) • T, M.toStarSubalgebra.smul_mem hT _⟩
  have ha : ‖a‖ < 1 := by
    change ‖(t:ℂ) • T‖ < 1
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (by dsimp [t]; positivity)]
    exact (inv_mul_lt_iff₀ (by linarith : 0 < 1+ε)).mpr (by linarith)
  obtain ⟨u,hu⟩ := strict L hL h₁ ha hε
  have hU : u.val.val ∈ unitary (H →L[ℂ] H) :=
    ⟨congrArg Subtype.val u.property.1,congrArg Subtype.val u.property.2⟩
  refine ⟨⟨u.val.val,hU⟩,u.val.property,le_trans ?_ hu⟩
  have he : L a = t * (⟪x,T y⟫_ℂ).re := by
    change (⟪x,(t:ℂ) • T y⟫_ℂ).re = _
    rw [inner_smul_right,Complex.re_ofReal_mul]
  rw [he,le_sub_iff_add_le]
  apply (le_inv_mul_iff₀ (by linarith : 0 < 1+ε)).mpr
  nlinarith only [ho,sq_nonneg ε]

end Align

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {x y : H} {ε : ℝ}

/-- Align the purifications using only an operation in the commutant. -/
theorem exists_unitary (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hε : 0 < ε)
    (h : Align.Close M x y ε) :
    ∃ U : unitary (H →L[ℂ] H), U.val ∈ M.commutant ∧ ‖x-U.val y‖^2 ≤ 8*ε := by
  have : Nontrivial H := ⟨x,0,fun e => by simp [e] at hx⟩
  obtain ⟨T,hT,hn,ho⟩ := Align.contraction hx hy hε.le h
  obtain ⟨U,hU,hu⟩ := Align.lift hx hy hε hT hn ho
  refine ⟨U,hU,?_⟩
  rw [norm_sub_sq (𝕜 := ℂ),Unitary.norm_map U,hx,hy]
  change 1^2 - 2 * (⟪x,U.val y⟫_ℂ).re + 1^2 ≤ 8*ε
  linarith only [hu]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read
end
