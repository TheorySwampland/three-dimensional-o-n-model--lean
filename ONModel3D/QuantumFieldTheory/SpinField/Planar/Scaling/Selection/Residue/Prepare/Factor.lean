module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare.Cancel

/-! Preparing a product prepares each analytic factor, including
old coordinate divisors carried into a lower-dimensional chart. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare

open Filter Finsupp
open scoped Topology

variable {ι : Type} [Fintype ι] {f g u : (ι → ℝ) → ℝ}

private theorem peel [DecidableEq ι] (a : ι →₀ ℕ) (i : ι)
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (hu : AnalyticAt ℝ u 0)
    (he : ∀ᶠ x in 𝓝 0, f x * g x = mono (a + single i 1) x * u x)
    (hv : Vanishes i f) :
    ∃ p : (ι → ℝ) → ℝ, AnalyticAt ℝ p 0 ∧
      (∀ᶠ x in 𝓝 0, p x * g x = mono a x * u x) ∧
      f =ᶠ[𝓝 0] fun x => x i * p x := by
  obtain ⟨p,hp,hd⟩ := divide hf hv
  refine ⟨p,hp,dense_eq (hp.mul hg) ((mono_analytic a).mul hu) ?_,hd⟩
  filter_upwards [hd,he] with x hx hy hn
  rw [hx,mono_add,mono_single,mul_assoc,mul_comm (mono a x),mul_assoc] at hy
  exact mul_left_cancel₀ (hn i) hy

theorem split (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    (h : Prepared (fun x => f x * g x)) : Prepared f ∧ Prepared g := by
  classical
  obtain ⟨a,u,hu,hn,he⟩ := h
  induction a using mono_induction generalizing f g with
  | zero =>
    have h₀ : f 0 * g 0 = u 0 := by
      simpa [mono] using he.self_of_nhds
    have hne : f 0 * g 0 ≠ 0 := h₀.symm ▸ hn
    exact ⟨Prepared.unit hf (left_ne_zero_of_mul hne),
      Prepared.unit hg (right_ne_zero_of_mul hne)⟩
  | step a i ih =>
    have hv : Vanishes i (fun x => f x * g x) := by
      filter_upwards [he] with x hx h₀
      rw [hx,mono_add,mono_single,h₀,mul_zero,zero_mul]
    rcases hyperplane i hf hg hv with hl|hr
    · obtain ⟨p,hp,hp',hd⟩ := peel a i hf hg hu he hl
      obtain ⟨hv,hg'⟩ := ih hp hg hp'
      exact ⟨((Prepared.coord i).mul hv).congr hd,hg'⟩
    have h' : ∀ᶠ x in 𝓝 0, g x * f x = mono (a + single i 1) x * u x :=
      he.mono fun x hx => (mul_comm _ _).trans hx
    obtain ⟨p,hp,hp',hd⟩ := peel a i hg hf hu h' hr
    obtain ⟨hv,hf'⟩ := ih hp hf hp'
    exact ⟨hf',((Prepared.coord i).mul hv).congr hd⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare
