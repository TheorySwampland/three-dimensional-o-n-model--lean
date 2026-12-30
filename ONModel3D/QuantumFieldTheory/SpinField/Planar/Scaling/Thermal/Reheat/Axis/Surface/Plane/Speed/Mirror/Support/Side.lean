module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Block.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Support

/-! The two half-weights only use the nearest-neighbor collar of
the gate, uniformly in the thermal coupling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Support

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open CenterPlane
open Stiffness.Markov (level lower upper mirror reindex)
open scoped ComplexConjugate ComplexInnerProductSpace

open StatisticalMechanics.PhaseDiagram.Pressure
open Equator.Plane (Bit)
open Equator.Plane.Bridge (Row area area_plane hit flip_eq)
open Surface.Bridge (sideFactor)

variable (β : Band)

open Recovery.Plane.Sheet.Mirror.Support (hit_indicator neighborhood_near)

variable (s : Finset Bit) (g : Site → Rot 2)

private theorem flat_local :
    DependsOn (⇑(flatWeight (β : ℝ) 0 (area s) g))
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
    DependsOn (sideFactor β s g) ((neighborhood (area s) : Set Site) ∩ lower 0 0) := by
  intro σ τ h
  have hflat := flat_local β s g (fun u hu => h u ⟨hu.1,le_of_eq hu.2⟩)
  have hfront : front (β : ℝ) 0 (area s) g (flip 0 σ) =
      front (β : ℝ) 0 (area s) g (flip 0 τ) := by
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
    DependsOn (fun σ => sideFactor β s g (reindex (mirror 0 0) σ))
      ((neighborhood (area s) : Set Site) ∩ upper 0 0) := by
  intro σ τ h
  have hflat := flat_local β s g (fun u hu => h u ⟨hu.1,ge_of_eq hu.2⟩)
  have same_flat (ξ : Config) :
      flatWeight (β : ℝ) 0 (area s) g (flip 0 ξ) = flatWeight (β : ℝ) 0 (area s) g ξ :=
    depends_flatWeight (β : ℝ) (area_plane s) g (fun _ hu => flip_plane 0 ξ hu)
  have hfront : DependsOn (⇑(front (β : ℝ) 0 (area s) g))
      ((neighborhood (area s) : Set Site) ∩ upper 0 0) := by
    apply depends_front (β : ℝ) 0 g
    intro u hu
    have h0 : u 0 = 0 := area_plane s hu
    have he := (endpoints_mem (e := (u,0)) (mem_incident.mpr (Or.inl hu))).2
    exact ⟨⟨subset_neighborhood _ hu,ge_of_eq h0⟩,
      ⟨he,by change 0 ≤ (u + (Pi.single 0 1 : Site)) 0; simp [h0]⟩⟩
  simp only [flip_eq,sideFactor,same_flat,CenterPlane.flip_flip,hflat,hfront h]

theorem read_lower (x : Row s) (j : Fin 3) (m : ℤ) (h : ∀ u ∈ area s, u j ≤ m-1) :
    DependsOn (sideFactor β s g) (lower j m) ∧
    DependsOn (fun σ => sideFactor β s g (reindex (mirror 0 0) σ)) (lower j m) ∧
    DependsOn ((hit x).indicator (fun _ => (1:ℝ))) (lower j m) := by
  have hs : (neighborhood (area s) : Set Site) ⊆ lower j m := by
    intro v hv
    obtain ⟨u,hu,hvu⟩ := neighborhood_near hv
    have hv' := (abs_le.mp (hvu j)).2
    have hu' := h u hu
    change v j ≤ m
    omega
  exact ⟨(side_factor β s g).mono (Set.inter_subset_left.trans hs),
    (reflected_factor β s g).mono (Set.inter_subset_left.trans hs),
    (hit_indicator s x).mono ((Finset.coe_subset.mpr (subset_neighborhood _)).trans hs)⟩

theorem read_upper (x : Row s) (j : Fin 3) (m : ℤ) (h : ∀ u ∈ area s, m+1 ≤ u j) :
    DependsOn (sideFactor β s g) (upper j m) ∧
    DependsOn (fun σ => sideFactor β s g (reindex (mirror 0 0) σ)) (upper j m) ∧
    DependsOn ((hit x).indicator (fun _ => (1:ℝ))) (upper j m) := by
  have hs : (neighborhood (area s) : Set Site) ⊆ upper j m := by
    intro v hv
    obtain ⟨u,hu,hvu⟩ := neighborhood_near hv
    have hv' := (abs_le.mp (hvu j)).1
    have hu' := h u hu
    change m ≤ v j
    omega
  exact ⟨(side_factor β s g).mono (Set.inter_subset_left.trans hs),
    (reflected_factor β s g).mono (Set.inter_subset_left.trans hs),
    (hit_indicator s x).mono ((Finset.coe_subset.mpr (subset_neighborhood _)).trans hs)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Support
end
