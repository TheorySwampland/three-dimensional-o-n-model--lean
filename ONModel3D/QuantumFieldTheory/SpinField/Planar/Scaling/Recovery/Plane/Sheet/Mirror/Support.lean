module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Bridge.Factor

/-! The finite change-of-weight factors read only incident spins.
The two factors use opposite time sides, and a one-site spatial
margin puts both factors on the same side of a spatial reflection. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Support

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.PhaseDiagram.Pressure
open CenterPlane
open Stiffness.Markov (lower upper mirror reindex)
open Scaling.Equator.Plane (Bit)
open Scaling.Equator.Plane.Bridge (Row Config area area_plane agree hit sideFactor flip_eq)
open NonGaussian (betaChi)

private theorem target_near (e : LatticeBond) (j : Fin 3) : |target e j - e.1 j| ≤ (1:ℤ) := by
  by_cases h : e.2 = j <;> simp [target,h]

theorem neighborhood_near {D : Finset Site} {x : Site} (hx : x ∈ neighborhood D) :
    ∃ u ∈ D, ∀ j : Fin 3, |x j - u j| ≤ (1:ℤ) := by
  rcases Finset.mem_union.mp hx with h|h
  · exact ⟨x,h,fun _ => by simp⟩
  rcases Finset.mem_union.mp h with h|h
  · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h
    rcases mem_incident.mp he with hu|hu
    · exact ⟨e.1,hu,fun _ => by simp⟩
    · exact ⟨target e,hu,fun j => by rw [abs_sub_comm]; exact target_near e j⟩
  · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h
    rcases mem_incident.mp he with hu|hu
    · exact ⟨e.1,hu,target_near e⟩
    · exact ⟨target e,hu,fun _ => by simp⟩

theorem time_le_one {s : Finset Bit} {x : Site} (hx : x ∈ neighborhood (area s)) :
    |x 0| ≤ (1:ℤ) := by
  obtain ⟨u,hu,h⟩ := neighborhood_near hx
  simpa only [show u 0 = 0 from area_plane s hu,sub_zero] using h 0

variable (s : Finset Bit) (g : Site → Rot 2)

private theorem flat_local :
    DependsOn (⇑(flatWeight betaChi 0 (area s) g))
      ((neighborhood (area s) : Set Site) ∩ plane 0) := by
  intro σ τ h
  have hEnergy : DependsOn (⇑(energy 2 (flatBonds 0 (area s))))
      ((neighborhood (area s) : Set Site) ∩ plane 0) := by
    intro ξ η he
    rw [energy_apply,energy_apply]
    apply Finset.sum_congr rfl
    intro e hE
    obtain ⟨hi,hk⟩ := Finset.mem_filter.mp hE
    have ht : target e 0 = e.1 0 := by simp [target,hk]
    have h0 : e.1 0 = 0 := by
      rcases mem_incident.mp hi with hh|hh
      · exact area_plane s hh
      · exact ht.symm.trans (area_plane s hh)
    rw [bondValue_apply,bondValue_apply,he _ ⟨(endpoints_mem hi).1,h0⟩,
      he _ ⟨(endpoints_mem hi).2,ht.trans h0⟩]
  have hturn : ∀ x ∈ ((neighborhood (area s) : Set Site) ∩ plane 0),
      turn (area s) g σ x = turn (area s) g τ x := by
    intro x hx
    simp only [turn,h x hx]
  rw [flatWeight_apply,flatWeight_apply,hEnergy hturn,hEnergy h]

theorem side_factor :
    DependsOn (sideFactor s g) ((neighborhood (area s) : Set Site) ∩ lower 0 0) := by
  intro σ τ h
  have hflat := flat_local s g (fun u hu => h u ⟨hu.1,le_of_eq hu.2⟩)
  have hfront : front betaChi 0 (area s) g (flip 0 σ) =
      front betaChi 0 (area s) g (flip 0 τ) := by
    rw [front_apply,front_apply]
    apply Finset.prod_congr rfl
    intro u hu
    have h0 : u 0 = 0 := area_plane s hu
    let e : LatticeBond := (u - Pi.single 0 1,0)
    have he : target e = u := sub_add_cancel _ _
    have hn := (endpoints_mem (e := e) (mem_incident.mpr (Or.inr (he.symm ▸ hu)))).1
    have hn0 : (u - (Pi.single 0 1 : Site)) 0 ≤ 0 := by simp [h0]
    rw [normalWeight_apply,normalWeight_apply,flip_plane 0 σ h0,flip_plane 0 τ h0,
      flip_above 0 σ h0,flip_above 0 τ h0,
      h u ⟨subset_neighborhood _ hu,le_of_eq h0⟩,h _ ⟨hn,hn0⟩]
  rw [sideFactor,sideFactor,hflat,hfront]

theorem reflected_factor :
    DependsOn (fun σ => sideFactor s g (reindex (mirror 0 0) σ))
      ((neighborhood (area s) : Set Site) ∩ upper 0 0) := by
  intro σ τ h
  have hflat := flat_local s g (fun u hu => h u ⟨hu.1,ge_of_eq hu.2⟩)
  have same_flat (ξ : Config) :
      flatWeight betaChi 0 (area s) g (flip 0 ξ) = flatWeight betaChi 0 (area s) g ξ :=
    depends_flatWeight betaChi (area_plane s) g (fun _ hu => flip_plane 0 ξ hu)
  have hfront : DependsOn (⇑(front betaChi 0 (area s) g))
      ((neighborhood (area s) : Set Site) ∩ upper 0 0) := by
    apply depends_front betaChi 0 g
    intro u hu
    have h0 : u 0 = 0 := area_plane s hu
    have he := (endpoints_mem (e := (u,0)) (mem_incident.mpr (Or.inl hu))).2
    exact ⟨⟨subset_neighborhood _ hu,ge_of_eq h0⟩,
      ⟨he,by change 0 ≤ (u + (Pi.single 0 1 : Site)) 0; simp [h0]⟩⟩
  simp only [flip_eq,sideFactor,same_flat,CenterPlane.flip_flip,hflat,hfront h]

theorem hit_indicator (x : Row s) :
    DependsOn ((hit x).indicator (fun _ => (1:ℝ))) (area s : Set Site) := by
  intro σ τ h
  have he := agree (fun i hi => h i hi) x
  by_cases hσ : σ ∈ hit x
  · rw [Set.indicator_of_mem hσ,Set.indicator_of_mem (he.mp hσ)]
  · rw [Set.indicator_of_notMem hσ,Set.indicator_of_notMem (mt he.mpr hσ)]

theorem read_lower (x : Row s) (j : Fin 3) (m : ℤ) (h : ∀ u ∈ area s, u j ≤ m-1) :
    DependsOn (sideFactor s g) (lower j m) ∧
    DependsOn (fun σ => sideFactor s g (reindex (mirror 0 0) σ)) (lower j m) ∧
    DependsOn ((hit x).indicator (fun _ => (1:ℝ))) (lower j m) := by
  have hs : (neighborhood (area s) : Set Site) ⊆ lower j m := by
    intro v hv
    obtain ⟨u,hu,hvu⟩ := neighborhood_near hv
    have hv' := (abs_le.mp (hvu j)).2
    have hu' := h u hu
    change v j ≤ m
    omega
  exact ⟨(side_factor s g).mono (Set.inter_subset_left.trans hs),
    (reflected_factor s g).mono (Set.inter_subset_left.trans hs),
    (hit_indicator s x).mono ((Finset.coe_subset.mpr (subset_neighborhood _)).trans hs)⟩

theorem read_upper (x : Row s) (j : Fin 3) (m : ℤ) (h : ∀ u ∈ area s, m+1 ≤ u j) :
    DependsOn (sideFactor s g) (upper j m) ∧
    DependsOn (fun σ => sideFactor s g (reindex (mirror 0 0) σ)) (upper j m) ∧
    DependsOn ((hit x).indicator (fun _ => (1:ℝ))) (upper j m) := by
  have hs : (neighborhood (area s) : Set Site) ⊆ upper j m := by
    intro v hv
    obtain ⟨u,hu,hvu⟩ := neighborhood_near hv
    have hv' := (abs_le.mp (hvu j)).1
    have hu' := h u hu
    change m ≤ v j
    omega
  exact ⟨(side_factor s g).mono (Set.inter_subset_left.trans hs),
    (reflected_factor s g).mono (Set.inter_subset_left.trans hs),
    (hit_indicator s x).mono ((Finset.coe_subset.mpr (subset_neighborhood _)).trans hs)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Support
end
