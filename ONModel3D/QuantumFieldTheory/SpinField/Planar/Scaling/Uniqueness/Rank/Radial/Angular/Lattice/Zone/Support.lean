module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Zone

/-! Every site in the common support avoids the initial word.
The four magnetic normalizations split into the two site products. -/
@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer

open scoped Topology

variable {a : Sheet}

namespace Zone

variable (Z : Zone)

theorem initial_disjoint (R : Initial.Region a) :
    Disjoint (ofRegion R).points (Set.range a.z) := by
  refine Set.disjoint_left.mpr ?_
  rintro x hx ⟨j,rfl⟩
  obtain ⟨i,y,hy,he⟩ := Set.mem_iUnion.mp hx
  exact (Fin.append_injective_iff.mp (R.pair hy).1).2.2 i j he

theorem pair_apart (R : Initial.Region a) (α : ℝ) :
    ((ofRegion R).pair α).Apart (Track.fixed α a Unit) :=
  Track.apart_of_sets _ _ (ofRegion R).points_compact (Set.finite_range a.z).isCompact
    (fun p => (ofRegion R).in_points _ p.property) (fun _ j => Set.mem_range_self j)
    (initial_disjoint R)

theorem quad_apart (R : Initial.Region a) (α : ℝ) (b : Bool) :
    ((ofRegion R).quad α b).Apart (Track.fixed α a Unit) := by
  refine Track.apart_of_sets _ _ (ofRegion R).points_compact (Set.finite_range a.z).isCompact
    ?_ (fun _ j => Set.mem_range_self j) (initial_disjoint R)
  intro u i
  have h₁ := (ofRegion R).in_points _ u.property.1.1
  have h₂ := (ofRegion R).in_points _ u.property.1.2
  fin_cases i
  · exact h₁ 0
  · exact h₁ 1
  · exact h₂ 0
  exact h₂ 1

theorem quad_mass (α Δ : ℝ) (b : Bool) (u : ↥Z.clear) :
    ((Z.quad α b).sheet u).mass Δ =
      ((Z.pair α).sheet ⟨u.val.1,u.property.1.1⟩).mass Δ *
      ((Z.pair α).sheet ⟨u.val.2,u.property.1.2⟩).mass Δ := by
  change (∏ i : Fin 4, Buffer.mass Δ (four u.val i)) =
    (∏ i : Fin 2, Buffer.mass Δ (two u.val.1 i)) * ∏ i : Fin 2, Buffer.mass Δ (two u.val.2 i)
  rw [Fin.prod_univ_four,Fin.prod_univ_two,Fin.prod_univ_two,mul_assoc _ _ (Buffer.mass _ _)]
  rfl

theorem pair_mass_continuous (α Δ : ℝ) :
    Continuous (fun p => ((Z.pair α).sheet p).mass Δ) := by
  change Continuous (fun p : ↥Z.site => ∏ i, Buffer.mass Δ (two p.val i))
  refine continuous_finsetProd _ fun i _ => ?_
  have h := continuous_radius.comp ((continuous_apply i).comp (continuous_two.comp
    (continuous_subtypeVal : Continuous (fun p : ↥Z.site => p.val))))
  exact h.rpow_const fun p => Or.inl (radius_pos ((Z.valid _ p.property).2.1 i)).ne'

end Zone

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice
end
