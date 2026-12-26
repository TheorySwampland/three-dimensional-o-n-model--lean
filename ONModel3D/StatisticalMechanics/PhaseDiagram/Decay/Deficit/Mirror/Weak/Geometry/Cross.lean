module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak.Geometry.Far

/-! Every part straddling a selected cluster admits the corresponding renewal cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak.Geometry

open Finset Cumulant
open Cumulant.Model (IsFace)
open QFTInfra.LatticeMaximalCorrelation (Normal)


variable {B f n g W R k K : ℕ} {A : Layout B f} {ε b s X : ℝ} {r : Fin n → Fin B}
    {D : Finset (Tag f n)} {ξ : Tag f n → Site} {z : Tag f n → Mark}

variable {x : Endpoint f n → Site} {U : Finset ↥D} {i j : Endpoint f n}

theorem Placed.cross (hx : Placed A W D ξ x X) (hv : Room K b X)
    {P : Finset (Endpoint f n)} (hP : P ⊆ Box.ends D) (hU : U ∈ sets A X D ξ)
    (hM : Meets U P) :
    Cross (fun i : ↥P => x i) (W * top X) (W * step X) (side U P) := by
  obtain ⟨v,hh,hf⟩ := hx.far hv hU
  refine ⟨hM.1,hM.2,fun i hi j hj =>
    hx.near hv hU (mem_side.mp hi) (mem_side.mp hj),v,hh,fun i hi j hj => ?_⟩
  exact hf i (mem_side.mp hi) j (mem_over.mp (hP j.property)) (mt mem_side.mpr hj)

theorem Placed.assign (hx : Placed A W D ξ x X) (hv : Room K b X)
    (hD : 2 < #D) {π : Finpartition (Box.ends D)} (hπ : Linked Prod.fst D π.parts) :
    ∃ d : Finset (Endpoint f n) → ℕ, #(sets A X D ξ) ≤ ∑ P ∈ π.parts, d P ∧
      ∀ P ∈ π.parts, Marks (fun i : ↥P => x i) (W * top X) (W * step X) (d P) := by
  refine Geometry.assign hπ hD (fun U hu => ?_)
    (kept_disjoint hv.separated _ _) (fun _ hP _ hU => hx.cross hv hP hU)
  have h := (mem_kept.mp hu).1
  exact ⟨h.exists_mem,h.small⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak.Geometry
end
