module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Jump.Test

/-! A compact family of tuples has a uniform gap between the plane and
the marks that stay off it. This supplies one time cutoff on the family. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Jump

open Set Filter MeasureTheory QFTInfra.Foundation
open scoped Topology ContDiff

variable {n : ℕ} {Y : Set (Config 2 n)} {f : ℂ → ℝ}

theorem moving_cutoff (hY : IsCompact Y) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (he : ∀ i, (∀ y ∈ Y, y i 0 = 0 ∧ f =ᶠ[𝓝 ⟨y i 1,y i 2⟩] fun _ => 1) ∨
      (∀ y ∈ Y, y i 0 ≠ 0)) :
    ∃ (c : Fin n → ℝ) (g : Point 2 → ℝ), ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      (∀ y ∈ Y, ∀ i, g =ᶠ[𝓝 (y i)] fun _ => c i) ∧
      (∀ y ∈ Y, ∀ i, y i 0 ≠ 0 → c i = 0) ∧
      ∀ᶠ t in 𝓝 0, ∀ z : ℂ, g ![t,z.re,z.im] = f z := by
  have h (i : Fin n) : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ y ∈ Y, y i 0 ≠ 0 → r < dist (y i 0) 0 := by
    rcases he i with hi | hi
    · exact .of_forall fun _ y hy hn => (hn (hi y hy).1).elim
    let t : Config 2 n → ℝ := fun y => y i 0
    have ht : Continuous t := (continuous_apply 0).comp (continuous_apply i)
    have h₀ : (0:ℝ) ∈ (t '' Y)ᶜ := by
      rintro ⟨y,hy,hz⟩
      exact hi y hy hz
    obtain ⟨δ,hδ,hgap⟩ := Metric.mem_nhds_iff.mp
      ((hY.image ht).isClosed.isOpen_compl.mem_nhds h₀)
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr y hy _
    exact hr.2.trans_le (le_of_not_gt fun hs => hgap (Metric.mem_ball.mpr hs) ⟨y,hy,rfl⟩)
  have hr : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,hg⟩ := (hr.and (eventually_all.mpr h)).exists
  have hv (i : Fin n) : ∃ a : ℝ, ∀ y ∈ Y,
      (y i 0 = 0 ∧ f =ᶠ[𝓝 ⟨y i 1,y i 2⟩] fun _ => a) ∨ (y i 0 ≠ 0 ∧ a = 0) := by
    rcases he i with hi | hi
    · exact ⟨1,fun y hy => Or.inl (hi y hy)⟩
    exact ⟨0,fun y hy => Or.inr ⟨hi y hy,rfl⟩⟩
  choose c hv using hv
  obtain ⟨g,hs,hb,heq,ht⟩ := test_cylinder_gap (Y := Y) (c := c) hr (fun y hy i => hg i y hy)
    hf hc (fun y hy i => hv i y hy)
  exact ⟨c,g,hs,hb,heq,fun y hy i hi =>
    ((hv i y hy).resolve_left (fun h => hi h.1)).2,ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Jump
end
