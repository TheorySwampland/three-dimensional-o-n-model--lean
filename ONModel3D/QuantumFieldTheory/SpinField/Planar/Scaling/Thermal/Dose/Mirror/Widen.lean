module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Mirror.Singlet

/-! Right continuity of the finite heat bands. The enlargement is
chosen inside a single fiber and may depend on that fiber. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Mirror

open Selection.Threshold
open scoped InnerProductSpace

variable {P : Fiber} {Ω : P.E} {e : ℝ}

theorem band_right (P : Fiber) (e : ℝ) :
    ∃ b > e, band P.heat b = band P.heat e := by
  classical
  have h : ∃ n, ∃ b > e, Module.finrank ℝ (band P.heat b) = n :=
    ⟨_,e+1,by linarith,rfl⟩
  obtain ⟨b,hb,hmin⟩ := Nat.find_spec h
  refine ⟨b,hb,le_antisymm (iSup_le ?_) (band_mono hb.le)⟩
  intro t y hy
  rcases le_or_gt (t:ℝ) e with ht | ht
  · exact level_le_band ht hy
  obtain ⟨m,hm,hmt⟩ := exists_between ht
  have he : band P.heat m = band P.heat b := by
    by_contra hn
    have hl := Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_of_ne (band_mono (T := P.heat) (hmt.le.trans t.property)) hn)
    exact (Nat.find_min' h ⟨m,hm,rfl⟩).not_gt (hl.trans_eq hmin)
  have h₁ : y ∈ band P.heat m := he.symm ▸ level_le_band t.property hy
  have h₂ : y ∈ (band P.heat m)ᗮ := by
    rw [band,← Submodule.iInf_orthogonal]
    refine (Submodule.mem_iInf _).mpr fun u z hz => ?_
    have hlt := Real.exp_lt_exp.mpr (neg_lt_neg (lt_of_le_of_lt u.property hmt))
    exact P.symmetric.orthogonalFamily_eigenspaces.pairwise hlt.ne hy z hz
  rw [inner_self_eq_zero.mp (h₂ y h₁)]
  exact Submodule.zero_mem _

theorem Gap.widen (hg : Gap P Ω e) : ∃ α > (0:ℝ), Gap P Ω (e+α) := by
  obtain ⟨b,hb,he⟩ := band_right P e
  refine ⟨b-e,sub_pos.mpr hb,?_⟩
  rw [show e + (b-e) = b by ring]
  refine ⟨fun χ => ?_,?_⟩
  · by_contra! hl
    apply P.ground_not_magnetic χ
    apply band_le_magnetic hg.charge
    rw [← he]
    exact level_le_band hl (P.eigen χ)
  · rw [singlet,he]
    exact hg.simple

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Mirror
