module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spatial.Equivalent

/-! Make the upper and lower cuts adjacent to one projected value. All other positions can remain fixed, including coincident projections in other coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spatial

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.LatticeMaximalCorrelation (Normal)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (latticePoint translationSite norm_latticePoint_translationSite_sub_le)
open Long.Profile (Selected)
open scoped Topology
variable {α : Type*} {ι : Type} {f : Filter α}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {v : α → ℕ} {X Y : ι → Point 2}
    {x y z : α → ι → Site} {s t δ C η : ℝ} {i : ι} {j k : Fin 3}

variable {p : Projection} {P : ι → Prop} [DecidablePred P]
  {u : ℝ} {m : α → ℕ} {d : α → ℤ}
variable [Fintype ι] {q : ι → Label}

theorem level_lt (p : Projection) (X : ι → Point 2) (i : ι) :
    ∃ u, Cuts p (fun a => p.height (X i) < p.height (X a)) u X 0 := by
  let c := p.height (X i)
  have h : ∀ᶠ u in 𝓝 c, ∀ a, c < p.height (X a) → u < p.height (X a) := by
    refine eventually_all.mpr fun a => ?_
    by_cases he : c < p.height (X a)
    · exact (gt_mem_nhds he).mono fun _ h _ => h
    exact Eventually.of_forall fun _ h => (he h).elim
  obtain ⟨u,hu,hg⟩ := ((show ∀ᶠ u in 𝓝[>] c, c < u from self_mem_nhdsWithin).and
    (h.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨u,?_⟩
  simp only [Cuts,mul_zero,add_zero]
  exact ⟨hg,fun a ha => lt_of_le_of_lt (le_of_not_gt ha) hu⟩

theorem level_le (p : Projection) (X : ι → Point 2) (i : ι) :
    ∃ u, Cuts p (fun a => p.height (X i) ≤ p.height (X a)) u X 0 := by
  let c := p.height (X i)
  have h : ∀ᶠ u in 𝓝 c, ∀ a, p.height (X a) < c → p.height (X a) < u := by
    refine eventually_all.mpr fun a => ?_
    by_cases he : p.height (X a) < c
    · exact (lt_mem_nhds he).mono fun _ h _ => h
    exact Eventually.of_forall fun _ h => (he h).elim
  obtain ⟨u,hu,hg⟩ := ((show ∀ᶠ u in 𝓝[<] c, u < c from self_mem_nhdsWithin).and
    (h.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨u,?_⟩
  simp only [Cuts,mul_zero,add_zero]
  exact ⟨fun a ha => hu.trans_le ha,fun a ha => hg a (lt_of_not_ge ha)⟩

def isolated [DecidableEq ι] (i : ι) (p : Projection) (d : α → ℤ)
    (x : α → ι → Site) := fun a j => if j = i then d a • p.n.v + x a j else x a j

theorem Sequence.one [DecidableEq ι] (h : Sequence ν η f v) (q : ι → Label)
    (hi : Function.Injective X) (hp : Function.Injective (p.height ∘ X))
    (i : ι) (hx : Lift f v x X) (hd : Tendsto (fun a => (d a:ℝ) / 2^(v a)) f (𝓝 0)) :
    Same ν f v q x (isolated i p d x) := by
  obtain ⟨u,hu⟩ := level_lt p X i
  obtain ⟨w,hw⟩ := level_le p X i
  let A := fun a => p.height (X i) < p.height (X a)
  let B := fun a => p.height (X i) ≤ p.height (X a)
  have hn : Tendsto (fun a => ((-d a:ℤ):ℝ)/2^(v a)) f (𝓝 0) := by
    simpa only [Int.cast_neg,neg_div,neg_zero] using hd.neg
  have he : move p B (fun a => -d a) (move p A d x) = isolated i p d x := by
    funext a k
    rcases lt_trichotomy (p.height (X i)) (p.height (X k)) with ht|ht|ht
    · have hne : k ≠ i := fun he => ht.ne (he ▸ rfl)
      simp only [A,B,move,Word.splitSites,isolated,ite_eq_left ht,ite_eq_left ht.le,ite_eq_right hne]
    · have he : i = k := hp ht
      subst k
      simp [A,B,move,Word.splitSites,isolated]
    · have hne : k ≠ i := fun he => ht.ne (he ▸ rfl)
      simp [A,B,move,Word.splitSites,isolated,ht.not_ge,ht.not_gt,hne]
  rw [← he]
  exact (h.shift q hi hu hx hd).trans (h.shift q hi hw (hx.still p A hd) hn)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spatial
end
