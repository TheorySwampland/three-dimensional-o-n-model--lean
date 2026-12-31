module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Panel.Forms
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Bright.Bounded

/-! The charged identity is linear on finite combinations. For fixed
height the two caps are continuous on the relevant strong-star net,
so the side estimate passes to the operator without taking a limit
of the sides themselves. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Panel

open Filter
open Thermal.Dose.Transport.Physical
open Cylinder (cap EdgeBound sidePrice)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {P : Set H} {C D s r : ℝ}
    {A : H →L[ℂ] H} {Ω : H}
    {F G : (H →L[ℂ] H) → ℝ → ℂ → Fin 3 → ℂ}
    (hs : 0 < s) (hr : 0 < r)
    (hreg : ∀ B, Cylinder.Regular s r (F B) ∧ Cylinder.Regular s r (G B))
    (hbound : ∀ B ∈ M, EdgeBound s r (F B) (C*‖B‖) ∧ EdgeBound s r (G B) (C*‖B‖))
    (hf : ∀ B B', F (B+B') = F B + F B') (hg : ∀ B B', G (B+B') = G B + G B')
    (hfs : ∀ (c : ℂ) B, F (c • B) = c • F B)
    (hgs : ∀ (c : ℂ) B, G (c • B) = c • G B)
    (L : H →L[ℂ] ℂ)
    (hseed : ∀ B ∈ Bright.contractions M P, L (B Ω) + boundary s r (F B) (G B) = 0)

include hs hr hreg hbound hf hg hfs hgs hseed

private theorem linear (hA : A ∈ Submodule.span ℂ (Bright.contractions M P)) :
    L (A Ω) + boundary s r (F A) (G A) = 0 := by
  induction hA using Submodule.span_induction with
  | mem B hB => exact hseed B hB
  | zero =>
    have h₀ := boundary_smul s r (0:ℂ) (F 0) (G 0)
    rw [← hfs,← hgs,zero_smul,zero_smul] at h₀
    rw [h₀,_root_.zero_apply,map_zero,zero_add]
  | add B B' hB hB' ih ik =>
    obtain ⟨hl,hu⟩ := hbound B (Bright.span_mem hB)
    obtain ⟨hl',hu'⟩ := hbound B' (Bright.span_mem hB')
    rw [hf,hg,boundary_add hs hr (hreg B).1 (hreg B).2 (hreg B').1 (hreg B').2
      hl hu hl' hu',_root_.add_apply,map_add,add_add_add_comm,ih,ik,add_zero]
  | smul c B _ ih =>
    rw [hfs,hgs,boundary_smul,_root_.smul_apply,map_smul,← smul_add,ih,smul_zero]

theorem estimate (hC : 0 < C)
    {ι : Type*} {l : Filter ι} [l.NeBot] {B : ι → H →L[ℂ] H}
    (hb : ∀ i, B i ∈ Submodule.span ℂ (Bright.contractions M P) ∧ ‖B i‖ < D)
    (h₁ : Tendsto (fun i => B i Ω) l (𝓝 (A Ω)))
    (h₂ : Tendsto (fun i => cap s r (F (B i))) l (𝓝 (cap s r (F A))) ∧
      Tendsto (fun i => cap s r (G (B i))) l (𝓝 (cap s r (G A)))) :
    ‖L (A Ω) - (cap s r (G A) - cap s r (F A))‖ ≤ 2*sidePrice s*(C*D)*r := by
  refine le_of_tendsto ((((L.continuous.tendsto _).comp h₁).sub (h₂.2.sub h₂.1)).norm)
    (.of_forall fun i => ?_)
  obtain ⟨hB,hD⟩ := hb i
  have ht := linear hs hr hreg hbound hf hg hfs hgs L hseed hB
  obtain ⟨h₃,h₄⟩ := hbound _ (Bright.span_mem hB)
  refine (boundary_bound hs hr h₃ h₄ ht).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hD.le hC.le)
    (mul_nonneg zero_le_two (Cylinder.sidePrice_nonneg s))) hr.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Panel
end
