module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Mirror.Singlet
import Mathlib.Topology.Order.Compact

/-! A finite heat band meets the centered magnetic sector first
at a genuine level. This does not assume that the magnetic sector
is the whole space or that every energy is a charge bottom. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral

open Selection.Threshold Mirror
open scoped InnerProductSpace

variable {P : Fiber} {Ω : P.E} {d e : ℝ}

def levels (P : Fiber) (e : ℝ) : Set ℝ :=
  {a | a ≤ e ∧ level P.heat a ≠ ⊥}

theorem strict (h : d < e) (he : level P.heat e ≠ ⊥) :
    band P.heat d < band P.heat e := by
  refine ⟨band_mono h.le,fun hl => he (eq_bot_iff.mpr ?_)⟩
  intro y hy
  have h₁ : y ∈ band P.heat d := hl (level_le_band le_rfl hy)
  have h₂ : y ∈ (band P.heat d)ᗮ := by
    rw [band,← Submodule.iInf_orthogonal]
    refine (Submodule.mem_iInf _).mpr fun t z hz => ?_
    have hlt := Real.exp_lt_exp.mpr (neg_lt_neg (lt_of_le_of_lt t.property h))
    exact P.symmetric.orthogonalFamily_eigenspaces.pairwise hlt.ne hy z hz
  rw [Submodule.mem_bot]
  exact inner_self_eq_zero.mp (h₂ y h₁)

theorem finite (P : Fiber) (e : ℝ) : (levels P e).Finite := by
  let f := fun d => Module.finrank ℝ (band P.heat d)
  have hs : StrictMonoOn f (levels P e) := fun _ _ _ hb h =>
    Submodule.finrank_lt_finrank_of_lt (strict h hb.2)
  exact Set.Finite.of_injOn (fun _ h => Submodule.finrank_mono
    (band_mono (T := P.heat) h.1)) hs.injOn (Set.finite_Iic (f e))

theorem last (h : singlet P Ω e ≠ ⊥) :
    ∃ a ∈ levels P e, singlet P Ω a = singlet P Ω e := by
  have hn : (levels P e).Nonempty := by
    by_contra hh
    have he : band P.heat e ≤ ⊥ := by
      refine iSup_le fun t => le_of_eq ?_
      by_contra ht
      exact hh ⟨_,t.property,ht⟩
    exact h (eq_bot_iff.mpr (inf_le_right.trans he))
  obtain ⟨a,ha,hm⟩ := (finite P e).isCompact.exists_isGreatest hn
  have hb : band P.heat a = band P.heat e := by
    refine le_antisymm (band_mono ha.1) (iSup_le fun t => ?_)
    by_cases ht : level P.heat t = ⊥
    · rw [ht]
      exact bot_le
    exact level_le_band (hm ⟨t.property,ht⟩)
  exact ⟨a,ha,by rw [singlet,singlet,hb]⟩

def First (P : Fiber) (Ω : P.E) (d : ℝ) : Prop :=
  singlet P Ω d ≠ ⊥ ∧ ∀ a < d, singlet P Ω a = ⊥

theorem first (h : singlet P Ω e ≠ ⊥) : ∃ d ≤ e, First P Ω d := by
  let S := {a | a ∈ levels P e ∧ singlet P Ω a ≠ ⊥}
  have hf : S.Finite := (finite P e).subset fun _ ha => ha.1
  obtain ⟨a,ha,he⟩ := last h
  have hn : S.Nonempty := ⟨a,ha,by rwa [he]⟩
  obtain ⟨d,⟨hd,h₁⟩,hm⟩ := hf.isCompact.exists_isLeast hn
  refine ⟨d,hd.1,h₁,?_⟩
  intro b hb
  by_contra hne
  obtain ⟨c,hc,hc'⟩ := last hne
  have h₂ : c < d := hc.1.trans_lt hb
  exact h₂.not_ge (hm ⟨⟨h₂.le.trans hd.1,hc.2⟩,by rwa [hc']⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral
end
