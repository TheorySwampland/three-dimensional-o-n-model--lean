module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Volume.Half

/-! # A separating record splits the amplitude

Collect the sites of the upper half that can be reached from one end
without meeting the read sites. Every bond in the upper half either
touches this component or avoids it, so the amplitude after reading the
separating sites is a product of a function of each end. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Volume

open Filter MeasureTheory
open scoped Topology

open StatisticalMechanics
open Plane (layer place)
open UniqueCFT.Entropy

variable {n : ℕ} {Z A B : Finset Sweep.Site} {S T : Finset Site} {x y : Site}

open scoped Classical in
/-- Sites of the upper half connected to `A` off the read set. -/
def reach (n : ℕ) (A : Finset Sweep.Site) (S : Finset Site) : Finset Site :=
  (high n).filter fun x => ∃ a ∈ A, Relation.ReflTransGen (Step n S) (place a) x

open scoped Classical in
theorem mem_reach : x ∈ reach n A S ↔
    x ∈ high n ∧ ∃ a ∈ A, Relation.ReflTransGen (Step n S) (place a) x := by
  exact Finset.mem_filter

theorem mem_flat {a : Sweep.Site} {A : Finset Sweep.Site} : place a ∈ flat A ↔ a ∈ A :=
  ⟨fun h => by
    obtain ⟨b,hb,he⟩ := Finset.mem_image.mp h
    exact Plane.Weight.place_injective he ▸ hb,fun h => Finset.mem_image_of_mem _ h⟩

theorem flat_union (A B : Finset Sweep.Site) : flat (A ∪ B) = flat A ∪ flat B :=
  Finset.image_union _ _

theorem flat_disjoint (h : Disjoint A B) : Disjoint (flat A) (flat B) := by
  rw [Finset.disjoint_left]
  intro x ha hb
  obtain ⟨a,hi,rfl⟩ := Finset.mem_image.mp ha
  exact Finset.disjoint_left.mp h hi (mem_flat.mp hb)

theorem flat_time (h : x ∈ flat A) : x 0 = 0 := by
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
  rfl

section Separation

variable (c : Cut n Z A B T)

include c

theorem cover_flat : flat (layer n) = flat Z ∪ flat A ∪ flat B := by
  rw [← c.cover,flat_union,flat_union]

theorem box_layer : flat Z ∪ flat A ∪ flat B ⊆ box n :=
  (cover_flat c) ▸ fun _ hx => (mem_layer.mp hx).1

theorem left_free {a : Sweep.Site} (ha : a ∈ A) : place a ∉ flat Z ∪ T := by
  rw [Finset.mem_union,not_or]
  exact ⟨fun h => Finset.disjoint_left.mp c.left (mem_flat.mp h) ha,
    fun h => (c.positive _ h).ne' rfl⟩

theorem right_free (h : x ∈ flat B) : x ∉ reach n A (flat Z ∪ T) := by
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp h
  intro hx
  obtain ⟨_,a,ha,hr⟩ := mem_reach.mp hx
  exact c.separates a ha b hb hr

theorem start (h : x ∈ flat A) : x ∈ reach n A (flat Z ∪ T) := by
  have hb := box_layer c (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
  exact mem_reach.mpr ⟨mem_high.mpr ⟨hb,le_rfl⟩,a,ha,.refl⟩

theorem reach_free (h : x ∈ reach n A (flat Z ∪ T)) : x ∉ flat Z ∪ T := by
  obtain ⟨_,a,ha,hr⟩ := mem_reach.mp h
  rcases hr.cases_tail with he|⟨y,_,hs⟩
  · exact he ▸ left_free c ha
  exact hs.2.1.2.2

theorem grow (h : x ∈ reach n A (flat Z ∪ T)) (hy : y ∈ high n) (hs : y ∉ flat Z ∪ T)
    (ha : Adjacent x y) : y ∈ reach n A (flat Z ∪ T) := by
  obtain ⟨hx,a,ha',hr⟩ := mem_reach.mp h
  obtain ⟨h₁,h₂⟩ := mem_high.mp hx
  obtain ⟨h₃,h₄⟩ := mem_high.mp hy
  exact mem_reach.mpr ⟨hy,a,ha',hr.tail ⟨⟨h₁,h₂,reach_free c h⟩,⟨h₃,h₄,hs⟩,ha⟩⟩

/-- The amplitude after reading the plane and the separating record is a
product of a function of the first end and a function of the second. -/
theorem factor : ∃ f g : Config → ℝ, Continuous f ∧ Continuous g ∧ (∀ σ, 0 < f σ) ∧
    (∀ σ, 0 < g σ) ∧ DependsOn f ((flat Z ∪ flat A ∪ T : Finset Site) : Set Site) ∧
    DependsOn g ((flat Z ∪ flat B ∪ T : Finset Site) : Set Site) ∧
    ∀ σ, amp n (flat (layer n) ∪ T) σ = f σ * g σ := by
  let S := flat Z ∪ T
  let C := reach n A S
  let R := flat (layer n) ∪ T
  let p := fun e : Site × Fin 3 => e.1 ∈ C ∨ target e ∈ C
  let E := (inner n).filter p
  let F := (inner n).filter fun e => ¬ p e
  have he (σ : Config) : upper n σ = part E σ * part F σ := by
    rw [upper,part,part,← Real.exp_add,← mul_add,Finset.sum_filter_add_sum_filter_not]
  have hh {e : Site × Fin 3} (h : e ∈ inner n) (hs : share e ≠ 0) :
      e.1 ∈ high n ∧ target e ∈ high n :=
    ⟨mem_high.mpr ⟨(mem_inner.mp h).1,(share_ends hs).1⟩,
      mem_high.mpr ⟨(mem_inner.mp h).2,(share_ends hs).2⟩⟩
  have d₁ : DependsOn (part E) ((C ∪ S : Finset Site) : Set Site) := by
    refine part_depends fun e h hs => ?_
    obtain ⟨hi,hp⟩ := Finset.mem_filter.mp h
    obtain ⟨h₁,h₂⟩ := hh hi hs
    have hn (x y : Site) (hx : x ∈ C) (hy : y ∈ high n) (ha : Adjacent x y) :
        x ∈ C ∪ S ∧ y ∈ C ∪ S := by
      refine ⟨Finset.mem_union_left _ hx,?_⟩
      by_cases hm : y ∈ S
      · exact Finset.mem_union_right _ hm
      exact Finset.mem_union_left _ (grow c hx hy hm ha)
    rcases hp with hp|hp
    · exact hn _ _ hp h₂ ⟨e.2,Or.inl rfl⟩
    exact (hn _ _ hp h₁ ⟨e.2,Or.inr rfl⟩).symm
  have d₂ : DependsOn (part F) (C : Set Site)ᶜ := by
    refine part_depends fun e h _ => ?_
    exact not_or.mp (Finset.mem_filter.mp h).2
  have hb (σ : Config) : Continuous fun τ => blend R σ τ :=
    (continuous_blend R).comp (Continuous.prodMk_right σ)
  have hz := Real.sqrt_pos.mpr (total_pos n)
  refine ⟨fun σ => mean R (part E) σ / √(total n),mean R (part F),
    (continuous_mean (continuous_part E) R).div_const _,continuous_mean (continuous_part F) R,
    fun σ => div_pos (mean_pos (continuous_part E) (part_pos E) R σ) hz,
    mean_pos (continuous_part F) (part_pos F) R,?_,?_,?_⟩
  · intro σ τ h
    refine congrArg (· / √(total n)) (mean_depends d₁ R fun x hx => h x ?_)
    obtain ⟨hc,hr⟩ := hx
    rcases Finset.mem_union.mp hc with hc|hc
    · rcases Finset.mem_union.mp hr with hr|hr
      · rw [cover_flat c] at hr
        rcases Finset.mem_union.mp hr with hr|hr
        · exact Finset.mem_union_left _ hr
        exact (right_free c hr hc).elim
      exact Finset.mem_union_right _ hr
    rcases Finset.mem_union.mp hc with hc|hc
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hc)
    exact Finset.mem_union_right _ hc
  · intro σ τ h
    refine mean_depends d₂ R fun x hx => h x ?_
    obtain ⟨hc,hr⟩ := hx
    rcases Finset.mem_union.mp hr with hr|hr
    · rw [cover_flat c] at hr
      rcases Finset.mem_union.mp hr with hr|hr
      · rcases Finset.mem_union.mp hr with hr|hr
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hr)
        exact (hc (start c hr)).elim
      exact Finset.mem_union_left _ (Finset.mem_union_right _ hr)
    exact Finset.mem_union_right _ hr
  intro σ
  have e₁ : DependsOn (fun τ => part E (blend R σ τ)) (C : Set Site) := by
    intro τ ρ h
    refine d₁ fun x hx => ?_
    by_cases hr : x ∈ R
    · rw [blend_of_mem hr,blend_of_mem hr]
    rw [blend_of_notMem hr,blend_of_notMem hr]
    refine h x ((Finset.mem_union.mp hx).resolve_right fun hs => hr ?_)
    rcases Finset.mem_union.mp hs with hs|hs
    · exact Finset.mem_union_left _ ((cover_flat c) ▸
        Finset.mem_union_left _ (Finset.mem_union_left _ hs))
    exact Finset.mem_union_right _ hs
  have e₂ : DependsOn (fun τ => part F (blend R σ τ)) (C : Set Site)ᶜ := by
    intro τ ρ h
    refine d₂ fun x hx => ?_
    by_cases hr : x ∈ R
    · rw [blend_of_mem hr,blend_of_mem hr]
    rw [blend_of_notMem hr,blend_of_notMem hr]
    exact h x hx
  have hi := integral_mul ((continuous_part E).comp (hb σ)) ((continuous_part F).comp (hb σ))
    C e₁ e₂
  change mean R (upper n) σ / √(total n) = _
  rw [div_mul_eq_mul_div]
  refine congrArg (· / √(total n)) (Eq.trans ?_ hi)
  exact integral_congr_ae (.of_forall fun τ => he _)

end Separation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Volume
end
