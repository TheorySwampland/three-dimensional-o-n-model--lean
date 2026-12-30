module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Observation

/-! Extend the leading term from odd words to arbitrary finite local combinations that are odd as observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark

open Critical (Spacing)
open Letter.Period.Magnetic
open Short (lens lens_val)
open Slot (shrinkBy)
open Letter.Period.Magnetic.Germ (WeakBound)

variable {J : Type} [CommRing J] [Algebra ℝ J] {L : Space J →ₗ[J] J}
    {γ : ℝ} {h : J} {B : Spacing}

variable {x : Space J}

theorem cluster_odd (hb : Balanced L) (t : Short.Leading (moment L) B γ h)
    (hx : x ∈ inside J) :
    ∃ c : Fin 2 → J, ∀ O : Family, Exterior O → Odd O.1 →
      Asymptotic (radial J B) γ h x (magnet J c) (view L O) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨I,hI,rfl⟩ := hx
    rcases Nat.even_or_odd I.1 with he|ho
    · refine ⟨0,fun O hO hod μ => ⟨0,fun n => ?_⟩⟩
      dsimp only
      rw [hb.even hI.1 he hO hod,map_zero,map_zero,mul_zero,sub_zero,
        smul_zero,map_zero,abs_zero]
    obtain ⟨c,hc⟩ := odd_input t hI ho
    exact ⟨c,fun O hO _ => hc O hO⟩
  | zero =>
    refine ⟨0,fun _ _ _ => ?_⟩
    rw [map_zero]
    exact Asymptotic.input_zero
  | add x y _ _ hx hy =>
    obtain ⟨c,hc⟩ := hx
    obtain ⟨d,hd⟩ := hy
    refine ⟨c+d,fun O hO ho => ?_⟩
    rw [map_add]
    exact (hc O hO ho).input_add (hd O hO ho)
  | smul r x _ hx =>
    obtain ⟨c,hc⟩ := hx
    refine ⟨r • c,fun O hO ho => ?_⟩
    rw [map_smul]
    exact (hc O hO ho).input_smul r

theorem Polar.cluster (hx : Polar L B x) (hb : Balanced L)
    (t : Short.Leading (moment L) B γ h) :
    ∃ c : Fin 2 → J, ∀ O ∈ outside L, Asymptotic (radial J B) γ h x (magnet J c) O := by
  obtain ⟨c,hc⟩ := cluster_odd hb t hx.1
  have he : outside L ≤ tests (radial J B) γ h x (magnet J c) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨O,hO,rfl⟩
    rcases Nat.even_or_odd O.1 with h₁|h₁
    · change Asymptotic _ _ _ _ _ _
      intro μ
      refine ⟨0,fun n => ?_⟩
      dsimp only
      rw [hx.2 O hO h₁,hb.magnet hO h₁,mul_zero,sub_zero,smul_zero,map_zero,abs_zero]
    exact hc O hO h₁
  exact ⟨c,fun _ hO => he hO⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark
end
