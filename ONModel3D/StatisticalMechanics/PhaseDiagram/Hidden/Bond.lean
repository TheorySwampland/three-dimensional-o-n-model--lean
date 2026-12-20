module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden.Radial
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden.PlaneOrder
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Interior

/-! Plane bonds and the corresponding decrease of the angular coupling.
The coefficient multiplying the cosine contains both radii, as in
continuity/resample.md (4) and continuity/state.md, lines 19–23. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Hidden

open QuantumFieldTheory.SpinField.Critical
open Activation (Record pr continuous_pr)
open Amplitude (length length_nonneg length_le)

variable {N : ℕ+} {i j : Fin N}

def planeBond (i j : Fin N) (e : LatticeBond) : C(SpinConfiguration N,ℝ) :=
  ⟨_,continuous_planePair i j e.1 (target e)⟩

theorem planeBond_apply (i j : Fin N) (e : LatticeBond) (σ : SpinConfiguration N) :
    planeBond i j e σ = planePair i j e.1 (target e) σ := rfl

def planeTilt (i j : Fin N) (S : Finset LatticeBond) (d : LatticeBond → ℝ) :
    C(SpinConfiguration N,ℝ) :=
  ⟨fun σ => Real.exp (-(∑ e ∈ S, d e * planeBond i j e σ)),
    (continuous_finsetSum _ fun e _ => (planeBond i j e).continuous.const_mul (d e)).neg.rexp⟩

theorem planeTilt_apply (i j : Fin N) (S : Finset LatticeBond) (d : LatticeBond → ℝ)
    (σ : SpinConfiguration N) :
    planeTilt i j S d σ = Real.exp (-(∑ e ∈ S, d e * planeBond i j e σ)) := rfl

def radiusPair (U : Record i j) (e : LatticeBond) : ℝ := length U e.1 * length U (target e)

theorem radiusPair_mem (U : Record i j) (e : LatticeBond) :
    radiusPair U e ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (length_nonneg U _) (length_nonneg U _),
    (mul_le_of_le_one_right (length_nonneg U _) (length_le U _)).trans (length_le U _)⟩

def drop (S : Finset LatticeBond) (d : LatticeBond → ℝ) (D : Finset Site) (U : Record i j) :
    ↥(incidentBonds D) → ℝ :=
  XY.cut S (fun e => d e * radiusPair U e) D

def weighted (H : C(Record i j,ℝ)) (F : C(SpinConfiguration N,ℝ)) :
    C(SpinConfiguration N,ℝ) :=
  ⟨fun σ => H (pr i j σ) * F σ,(H.continuous.comp (continuous_pr i j)).mul F.continuous⟩

theorem weighted_apply (H : C(Record i j,ℝ)) (F : C(SpinConfiguration N,ℝ))
    (σ : SpinConfiguration N) : weighted H F σ = H (pr i j σ) * F σ := rfl

def Inside (S : Finset LatticeBond) (D : Finset Site) : Prop :=
  ∀ e ∈ S, e.1 ∈ D ∧ target e ∈ D

theorem Inside.subset {S : Finset LatticeBond} {D : Finset Site} (hS : Inside S D) :
    S ⊆ incidentBonds D :=
  fun e he => mem_incident.mpr (.inl (hS e he).1)

theorem eventually_inside (S : Finset LatticeBond) : ∀ᶠ D : Finset Site in atTop, Inside S D := by
  filter_upwards [eventually_ge_atTop (S.image Prod.fst ∪ S.image target)] with D hD e he
  exact ⟨hD (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)),
    hD (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he))⟩

end Hidden

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
