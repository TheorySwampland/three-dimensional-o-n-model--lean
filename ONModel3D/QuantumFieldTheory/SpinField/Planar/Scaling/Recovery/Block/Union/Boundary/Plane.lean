module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Unit.Separated

/-! A finite family of open rectangles or open exteriors has
boundary in finitely many coordinate planes, without any
separation assumption. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Union.Boundary.Plane

open QFTInfra.Foundation MeasureTheory

variable {u v x : Point 2}

theorem faces (hi : x ∉ Placement.inside u v) (ho : x ∉ Placement.outside u v) :
    ∃ j, x j = u j ∨ x j = v j := by
  by_contra h
  refine hi (fun j => ⟨?_,?_⟩)
  · exact (le_of_not_gt (fun he => ho ⟨j,.inl he⟩)).lt_of_ne
      (fun he => h ⟨j,.inl he.symm⟩)
  exact (le_of_not_gt (fun he => ho ⟨j,.inr he⟩)).lt_of_ne
    (fun he => h ⟨j,.inr he⟩)

theorem single {D : Set (Point 2)} (h : Unit.Rectangular D) :
    ∃ F : Finset (Fin 3 × ℝ), ∀ x ∈ frontier D, ∃ j ∈ F, x j.1 = j.2 := by
  classical
  have hD := h.open_set
  obtain ⟨u,v,_,he⟩ := h
  have hp : Continuous (fun x : Point 2 => (x,u,v)) := continuous_id.prodMk continuous_const
  have hd : Disjoint (Placement.inside u v) (Placement.outside u v) := by
    apply Set.disjoint_left.mpr
    rintro x hx ⟨j,hj|hj⟩
    · exact (hx j).1.not_ge hj.le
    exact (hx j).2.not_ge hj.le
  refine ⟨(Finset.univ.image fun j => (j,u j)) ∪ (Finset.univ.image fun j => (j,v j)),
    fun x hx => ?_⟩
  have hn : x ∉ D := by rw [← hD.interior_eq]; exact hx.2
  have hi : Placement.inside u v ⊆ (Placement.outside u v)ᶜ :=
    fun _ hx => Set.disjoint_left.mp hd hx
  have ho : Placement.outside u v ⊆ (Placement.inside u v)ᶜ :=
    fun _ hx => Set.disjoint_left.mp hd.symm hx
  have hh : ∃ j, x j = u j ∨ x j = v j := by
    rcases he with rfl|rfl
    · exact faces hn (closure_minimal hi
        (Placement.outside_open.preimage hp).isClosed_compl hx.1)
    exact faces (closure_minimal ho
      (Placement.inside_open.preimage hp).isClosed_compl hx.1) hn
  rcases hh with ⟨j,hj|hj⟩
  · exact ⟨(j,u j), Finset.mem_union.mpr (.inl (Finset.mem_image.mpr
      ⟨j,Finset.mem_univ _,rfl⟩)), hj⟩
  exact ⟨(j,v j), Finset.mem_union.mpr (.inr (Finset.mem_image.mpr
    ⟨j,Finset.mem_univ _,rfl⟩)), hj⟩

variable {I : Type} [Finite I] {D : I → Set (Point 2)}

theorem finite (h : ∀ i, Unit.Rectangular (D i)) :
    ∃ F : Finset (Fin 3 × ℝ), ∀ x ∈ frontier (⋃ i, D i), ∃ j ∈ F, x j.1 = j.2 := by
  classical
  let := Fintype.ofFinite I
  choose F hF using fun i => single (h i)
  refine ⟨Finset.univ.biUnion F,fun x hx => ?_⟩
  have hs : (⋃ i, D i) ⊆ ⋃ i, closure (D i) := Set.iUnion_mono fun _ => subset_closure
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (closure_minimal hs
    (isClosed_iUnion_of_finite fun _ => isClosed_closure) hx.1)
  obtain ⟨j,hj,hxj⟩ := hF i x ⟨hi,fun h' => hx.2 (interior_mono (Set.subset_iUnion D i) h')⟩
  exact ⟨j,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hj⟩,hxj⟩

theorem null (h : ∀ i, Unit.Rectangular (D i)) :
    volume (frontier (⋃ i, D i)) = 0 := by
  obtain ⟨F,hF⟩ := finite h
  have ha : ∀ᵐ x : Point 2, ∀ j : ↥F, x j.val.1 ≠ j.val.2 := by
    refine ae_all_iff.mpr fun j => ?_
    rw [ae_iff]
    have hp := Measure.pi_hyperplane (fun _ : Fin 3 => (volume : Measure ℝ)) j.val.1 j.val.2
    rw [← volume_pi] at hp
    simpa only [ne_eq,not_not] using hp
  rw [ae_iff] at ha
  apply measure_mono_null _ ha
  intro x he hx
  obtain ⟨j,hj,hxj⟩ := hF x he
  exact hx ⟨j,hj⟩ hxj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Union.Boundary.Plane
