module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum.Distant

/-! A forbidden region on parent sites only removes entire output supports. Every fiber over a remaining output survives intact. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology


variable {m : ℕ} {H r u δ : ℝ} {S P D T : Finset (Finset Site)}
    {C : Finset (Finset (Finset Site))} {Y : Finset Site}

open Vacuum (available distant)
variable {M : Finset Site}

theorem available_iff : D ⊆ available (lattice H) (title m) S M ↔
    D ⊆ S ∧ (lattice H).Apart (output m D) M := by
  constructor
  · intro h
    refine ⟨h.trans (filter_subset _ _),fun x hx => ?_⟩
    obtain ⟨Y,hY,hy⟩ := mem_output.mp hx
    exact (mem_filter.mp (h hY)).2 x hy
  rintro ⟨h,ha⟩ Y hY
  exact mem_filter.mpr ⟨h hY,ha.restrict (subset_output m hY) Subset.rfl⟩

theorem Includes.exterior (h : Includes m H S P) (M : Finset Site) :
    Includes m H (available (lattice H) (title m) S M) (distant (lattice H) P M) := by
  intro D hd hc
  obtain ⟨hs,ha⟩ := available_iff.mp hd
  exact mem_filter.mpr ⟨h _ hs hc,ha⟩

theorem choices_eq (ha : (lattice H).Apart Y M) (m : ℕ) (S : Finset (Finset Site)) :
    choices m H (available (lattice H) (title m) S M) Y = choices m H S Y := by
  ext D
  rw [mem_choices,mem_choices,available_iff]
  refine ⟨fun h => ⟨h.1.1,h.2⟩,?_⟩
  rintro ⟨hs,hc,rfl⟩
  exact ⟨⟨hs,ha⟩,hc,rfl⟩

theorem exterior_eq (ht : T ⊆ distant (lattice H) P M) (m : ℕ) (S : Finset (Finset Site))
    {E : Type*} [AddCommMonoid E] (f : Finset (Finset Site) → E) :
    (∑ c : Choice m H (available (lattice H) (title m) S M) T, f (assemble c)) =
      ∑ c : Choice m H S T, f (assemble c) := by
  let e : Choice m H (available (lattice H) (title m) S M) T ≃ Choice m H S T :=
    Equiv.piCongrRight fun Y => Equiv.subtypeEquiv (Equiv.refl _)
      (fun D => by rw [choices_eq (mem_filter.mp (ht Y.property)).2]; rfl)
  refine Fintype.sum_equiv e _ _ fun c => ?_
  rfl

theorem exterior (g : Geometry m H r u δ) (hp : Includes m H S P) (M : Finset Site)
    {E : Type*} [AddCommMonoid E] (f : Finset (Finset Site) → E) :
    (∑ D ∈ packets H (available (lattice H) (title m) S M), f D) =
      ∑ T ∈ (blocks (lattice H)).families (distant (lattice H) P M),
        ∑ c : Choice m H S T, f (assemble c) := by
  rw [regroup_sum g (hp.exterior M)]
  exact sum_congr rfl fun T ht => exterior_eq ((blocks _).mem_families.mp ht).1 _ _ f

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
