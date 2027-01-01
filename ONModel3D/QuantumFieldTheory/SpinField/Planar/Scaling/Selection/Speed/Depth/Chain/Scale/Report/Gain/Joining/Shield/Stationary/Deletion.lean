module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Stationary.Reflect

/-! The prices deleted by a low request are exactly those having a
selected stopping descendant in the short chart. This conclusion
uses the actual reporting tree and its first protected level. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Physical.Window

open Layer (Room Spot Issue ScaleMap)
open Layer.Issue (source)

variable {m j k n u d N r₀ K a : ℕ} {L P : Experiment.Layout m} {Λ Z : Finset Site}
    {T : Type} {R c ε δ τ : ℝ}
    {M : Layout T} {q : T → Spot P u}
    {H : Shield.Lattice.Mesh T R K} {π₀ : ScaleMap H τ r₀}
    {g : Room q H π₀ M} {E : Epoch P q M N k d}
    {I : Finset T} {ha : (I : Set T).Pairwise M.apart}

private theorem descend {A B : Finset P.Index} (hA : Closed A) (hB : Closed B)
    {x : P.Index} (hx : x ∈ A) (hy : x ∈ B) (hi : j ≤ P.level x) :
    ∃ y ∈ A, y ∈ B ∧ P.level y = j := by
  suffices ∀ l, ∀ y ∈ A, y ∈ B → j ≤ P.level y → P.level y = l →
      ∃ z ∈ A, z ∈ B ∧ P.level z = j from this _ x hx hy hi rfl
  intro l
  induction l with
  | zero =>
    intro y h₁ h₂ h₃ h₄
    exact ⟨y,h₁,h₂,by omega⟩
  | succ l ih =>
    intro y h₁ h₂ h₃ h₄
    by_cases he : P.level y = j
    · exact ⟨y,h₁,h₂,he⟩
    rcases y with y|y
    · change 0 = l+1 at h₄
      omega
    have hh := daughter_level (L := P) y (History.origin m)
    exact ih _ (hA y h₁ (History.origin m)) (hB y h₂ (History.origin m))
      (by omega) (by omega)

theorem removed_site (hz : ∀ z ∈ Z, (k+1,z) ∈ P.nodes)
    (hi : Cut.Request M a c ε I δ) (hk : k ≤ N)
    (hp : ∀ i ∈ I, M.pivot ≤ M.level i+d)
    {z : ↥Z} (hv : z ∈ ((frames g E).slice I ha).removed (shadows hz)) :
    ∃ x ∈ ((frames g E).slice I ha).bottom, x ∈ (shadows hz).sites z := by
  obtain ⟨i,hu,hm⟩ := mem_biUnion.mp hv
  obtain ⟨y,hy,ht⟩ := payment hz (q := q i) (mem_filter.mp hm).2
  have hs : y ∈ (q i).tree ∧ P.level (source (q i).home)-d ≤ P.level y := by
    rcases mem_union.mp hy with hh|hh
    · exact ⟨(q i).contains hh,((E.above i (hi.front hu)).mothers _ hh).le⟩
    obtain ⟨hv,hl⟩ := mem_filter.mp hh
    refine ⟨hv,?_⟩
    have := E.pivot
    have := E.rank i
    have := E.top i
    have := hp i hu
    omega
  obtain ⟨x,hx,h₁,h₂⟩ := descend (q i).closed ((shadows hz).closed z) hs.1 ht hs.2
  exact ⟨x,mem_biUnion.mpr ⟨i,hu,mem_filter.mpr ⟨hx,h₂⟩⟩,h₁⟩

theorem deleted (h : Experiment.Extends (region L Λ) P n) (he : n+1+j = k)
    (hz : ∀ z ∈ Z, (j+1,z) ∈ L.nodes) (hz' : ∀ z ∈ Z, (k+1,z) ∈ P.nodes)
    (hi : Cut.Request M a c ε I δ) (hk : k ≤ N)
    (hj : 2*M.width*a+d ≤ j)
    (hp : ∀ i ∈ I, M.pivot ≤ M.level i+d) :
    let F := (frames g E).slice I ha
    F.removed (shadows hz') = touching hz (chosen (L := region L Λ) h F.bottom) := by
  intro F
  refine Finset.ext fun z => ⟨fun hv => ?_,fun hv => ?_⟩
  · obtain ⟨x,hx,hy⟩ := removed_site (g := g) (E := E) (ha := ha) hz' hi hk hp hv
    have := hi.level (g := g) (E := E) (ha := ha) hk hx
    exact reflect_price h he hz hz' hx hy (by omega)
  obtain ⟨x,hx,hy⟩ := (touch_iff _ _ _).mp hv
  exact Classical.byContradiction fun hn => disjoint_left.mp (outside h he F hz hz' hn hx) hy (below_self ..)

end Physical.Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
