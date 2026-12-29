module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Seed.Definition

/-! The left and right supports still give a valid region when the incoming sheet moves. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Seed

open Critical Filter QFTInfra.Foundation Set
open Critical.Interaction hiding radius
open Stress.Insertion.Radial (Good good_open)
open Uniqueness.Rank.Radial.Angular
open Uniqueness.Rank.Radial.Angular.Initial (Region)
open scoped Topology

variable {a : Sheet}

theorem region_point (R : Region a) (hne : R.site.Nonempty) {x : Point 2}
    (hx : x ∈ R.left ∪ R.right) :
    x ≠ 0 ∧ radius x < 1 ∧ ∀ i, x ≠ a.z i := by
  obtain ⟨⟨u, v⟩, hu, hv⟩ := hne
  rcases hx with hx | hx
  · have h := R.valid x hx v hv
    exact ⟨h.2.1 (Fin.castAdd _ 0), h.2.2 (Fin.castAdd _ 0),
      (Fin.append_injective_iff.mp h.1).2.2 0⟩
  · have h := R.valid u hu x hx
    exact ⟨h.2.1 (Fin.castAdd _ 1), h.2.2 (Fin.castAdd _ 1),
      (Fin.append_injective_iff.mp h.1).2.2 1⟩

def RegionMove (R : Region a) (z : Config 2 a.n) : Prop :=
  Good z ∧ ∀ i, z i ∉ R.left ∪ R.right

theorem region_open (R : Region a) : IsOpen {z | RegionMove R z} := by
  have he : {z | RegionMove R z} = {z | Good z} ∩
      ⋂ i : Fin a.n, (fun z : Config 2 a.n => z i) ⁻¹' (R.left ∪ R.right)ᶜ := by
    ext z
    simp only [RegionMove, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage, mem_compl_iff]
  rw [he]
  exact (good_open _).inter (isOpen_iInter_of_finite fun i =>
    (R.compact_left.union R.compact_right).isClosed.isOpen_compl.preimage (continuous_apply i))

theorem eventually_region (R : Region a) (hne : R.site.Nonempty) :
    ∀ᶠ z in 𝓝 a.z, RegionMove R z :=
  (region_open R).mem_nhds ⟨a.good, fun i hx => (region_point R hne hx).2.2 i rfl⟩

def moveRegion (R : Region a) {z : Config 2 a.n} (hz : RegionMove R z) :
    Region ⟨a.n, a.q, z, hz.1⟩ := by
  refine ⟨R.left, R.right, R.compact_left, R.compact_right, fun x hx y hy => ?_⟩
  have hp := R.valid x hx y hy
  refine ⟨Fin.append_injective_iff.mpr
    ⟨(Fin.append_injective_iff.mp hp.1).1, hz.1.1, ?_⟩, ?_, ?_⟩
  · intro i j he
    apply hz.2 j
    change ![x, y] i = z j at he
    rw [← he]
    fin_cases i
    · exact Or.inl hx
    · exact Or.inr hy
  · intro i
    cases i using Fin.addCases with
    | left k => simpa only [Fin.append_left] using hp.2.1 (Fin.castAdd _ k)
    | right k => simpa only [Fin.append_right] using hz.1.2.1 k
  · intro i
    cases i using Fin.addCases with
    | left k => simpa only [Fin.append_left] using hp.2.2 (Fin.castAdd _ k)
    | right k => simpa only [Fin.append_right] using hz.1.2.2 k

theorem startAt_move (K : Kernel 2) (Δ : ℝ) (R : Region a) (κ : Location → ℝ) (t : ℝ)
    {z : Config 2 a.n} (hz : RegionMove R z) :
    startAt K Δ R κ t z = Initial.start K Δ (moveRegion R hz) κ t := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Seed
end
