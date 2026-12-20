module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.OneMarginal
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Slab

/-! Finite-product localization. At a new site the two tests are first
averaged against the measures already selected at all other sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Needle

open MeasureTheory Set Multi

variable {N : ℕ+} {i j : Fin N} {V : Type} [Fintype V]
    {F G : (V → Disc i j) → ℝ}

theorem localize_subset [Nontrivial (Transverse i j)] (hF : Continuous F) (hG : Continuous G)
    (hp : 0 < ∫ x, F x ∂discProduct i j V) (hq : 0 < ∫ x, G x ∂discProduct i j V)
    (S : Finset V) :
    ∃ μ : V → Measure (Disc i j), (∀ t, IsFiniteMeasure (μ t)) ∧
      (∀ t ∈ S, ∃ (c : Chord (Transverse i j)) (w : Profile), μ t = mappedLine c w) ∧
      (∀ t ∉ S, μ t = discLaw i j) ∧
      (0 < ∫ x, F x ∂Measure.pi μ) ∧ (0 < ∫ x, G x ∂Measure.pi μ) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => discLaw i j,fun _ => inferInstance,by simp,fun _ _ => rfl,hp,hq⟩
  | @insert t S ht ih =>
    obtain ⟨μ,hμ,hs,hr,h₁,h₂⟩ := ih
    have _ := hμ
    rw [integral_marginal μ t hF,hr t ht] at h₁
    rw [integral_marginal μ t hG,hr t ht] at h₂
    obtain ⟨c,w,hp',hq'⟩ := map_line_sign (marginal_continuous μ t hF)
      (marginal_continuous μ t hG) h₁ h₂
    refine ⟨Function.update μ t (mappedLine c w),update_finite μ t _,?_,?_,?_,?_⟩
    · intro s hs'
      by_cases h : s = t
      · subst s
        exact ⟨c,w,Function.update_self _ _ _⟩
      · rw [Function.update_of_ne h]
        exact hs s ((Finset.mem_insert.mp hs').resolve_left h)
    · intro s hs'
      have h : s ≠ t ∧ s ∉ S := by simpa using hs'
      rw [Function.update_of_ne h.1,hr s h.2]
    · rwa [integral_update μ t _ hF]
    · rwa [integral_update μ t _ hG]

def points (c : V → Chord (Transverse i j)) (u : V → unitInterval) : V → Disc i j :=
  fun t => (c t).point (u t)

omit [Fintype V] in
theorem points_continuous (c : V → Chord (Transverse i j)) : Continuous (points c) :=
  continuous_pi fun t => (c t).continuous_point.comp (continuous_apply t)

theorem integral_points (c : V → Chord (Transverse i j)) (w : V → Profile)
    (hF : Continuous F) :
    (∫ x, F x ∂Measure.pi (fun t => mappedLine (c t) (w t))) =
      ∫ u, F (points c u) ∂heightLaw w := by
  have hm : MeasurePreserving (points c) (heightLaw w)
      (Measure.pi (fun t => mappedLine (c t) (w t))) :=
    measurePreserving_pi _ _ (f := fun t => (c t).point)
      (fun t => ⟨(c t).continuous_point.measurable,rfl⟩)
  rw [← hm.map_eq,integral_map hm.measurable.aemeasurable hF.aestronglyMeasurable]

theorem localize_product [Nontrivial (Transverse i j)] (hF : Continuous F) (hG : Continuous G)
    (hp : 0 < ∫ x, F x ∂discProduct i j V) (hq : 0 < ∫ x, G x ∂discProduct i j V) :
    ∃ (c : V → Chord (Transverse i j)) (w : V → Profile),
      (0 < ∫ u, F (points c u) ∂heightLaw w) ∧ (0 < ∫ u, G (points c u) ∂heightLaw w) := by
  obtain ⟨μ,_,hs,_,h₁,h₂⟩ := localize_subset hF hG hp hq Finset.univ
  choose c w hw using fun t => hs t (Finset.mem_univ _)
  rw [funext hw,integral_points c w hF] at h₁
  rw [funext hw,integral_points c w hG] at h₂
  exact ⟨c,w,h₁,h₂⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Needle
end
