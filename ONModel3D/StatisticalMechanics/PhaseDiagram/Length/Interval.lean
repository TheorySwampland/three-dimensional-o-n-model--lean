module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.Optimum

/-! The interval argument of continuity/sphere.md, lines 64–72 and 84–92.
A strict advantage over the endpoint persists at a small positive
field. Each intermediate length is attained by an optimizer at a
positive field, as needed for the second application. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length

open Set Filter Topology

variable {Ω : Type*} {X Y F r : Ω → ℝ} {b m : ℝ}
  (hcurve : ∃ g : ℝ → ℝ, ContinuousOn g (Ioi 0) ∧ Tendsto g atTop (𝓝 m) ∧
    ∀ x, 0 < x → ∃ ω, Y ω = b ∧ x * X ω + F ω = constrained X Y F b x ∧
      X ω = Real.sqrt ((r ω)^2 - b^2) ∧ r ω = g x)
  (hr : ∀ ω, Y ω = b → r ω ≤ m) {q : Ω} {A : ℝ}
  (hq : Y q = b) (hs : A < F q) (he : ∀ ω, Y ω = b → r ω = m → F ω = A)
  (hmax : ∀ x, 0 < x → x * X q + F q ≤ constrained X Y F b x)

include hcurve hr hq hs he hmax

theorem exists_optimum_interval :
    ∃ d < m, ∀ l ∈ Ico d m, ∃ x > 0, ∃ ω, Y ω = b ∧
      x * X ω + F ω = constrained X Y F b x ∧
      X ω = Real.sqrt ((r ω)^2 - b^2) ∧ r ω = l := by
  obtain ⟨g,hg,ht,ho⟩ := hcurve
  have hq' : r q < m := lt_of_le_of_ne (hr q hq) fun h => hs.ne (he q hq h).symm
  have hz : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hl := (hz.mul_const (Real.sqrt (m^2 - b^2))).add_const A
  have hu := (hz.mul_const (X q)).add_const (F q)
  rw [zero_mul,zero_add] at hl hu
  have hp : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  obtain ⟨x,hx,hlt⟩ := (hp.and (hl.eventually_lt hu hs)).exists
  obtain ⟨ω,hω,hopt,hX,hrω⟩ := ho x hx
  have hgm : g x < m := by
    rw [← hrω]
    refine lt_of_le_of_ne (hr ω hω) fun hm => ?_
    have h := hmax x hx
    rw [← hopt,hX,he ω hω hm,hm] at h
    exact hlt.not_ge h
  refine ⟨max (r q) (g x),max_lt hq' hgm,?_⟩
  intro l hl
  obtain ⟨y,hy,rfl⟩ := Ico_subset_image_Ioi hg ht hx
    (show l ∈ Ico (g x) m from ⟨(le_max_right _ _).trans hl.1,hl.2⟩)
  exact ⟨y,hy,ho y hy⟩

theorem exists_length_interval : ∃ d < m, Ico d m ⊆ r '' {ω | Y ω = b} := by
  obtain ⟨d,hd,ho⟩ := exists_optimum_interval hcurve hr hq hs he hmax
  refine ⟨d,hd,?_⟩
  intro l hl
  obtain ⟨_,_,ω,hω,_,_,hrω⟩ := ho l hl
  exact ⟨ω,hω,hrω⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length
end
