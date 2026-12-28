module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Joint.Estimate

/-!
# Passing the angular estimate to the original lattice observations
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist Filter
open MeasureTheory hiding average
open scoped Topology

namespace Joint

open Construction.WallGate

variable {K : Type} [Fintype K] {Ω Γ : Finset Site}
    {D S T : K → Finset Site} {C : K → ℝ} {β : ℝ}

def observeAngles (Ω : Finset Site) (F : Table ↥Ω) (σ : SpinConfiguration 2) :=
  F (fun i => XY.point (σ i.val))

theorem observe_continuous {F : Table ↥Ω} (hf : Continuous F) :
    Continuous (observeAngles Ω F) :=
  hf.comp (continuous_pi fun i => XY.point.continuous.comp (continuous_apply i.val))

theorem observe_reads {F : Table ↥Ω} {P : Finset Site} (hf : Reads F (region Ω P)) :
    DependsOn (observeAngles Ω F) (P : Set Site) :=
  fun _ _ he => hf _ _ fun _ hi => congrArg XY.point (he _ (mem_region.mp hi))

theorem sample_observe (F : Table ↥Ω) : sample Ω (observeAngles Ω F) = F := by
  funext z
  change F (fun i => XY.point (fillRegion Ω (exterior 0) ((XY.points ↥Ω).symm z) i.val)) = F z
  apply congrArg F
  funext i
  rw [fillRegion, dite_eq_left i.property]
  exact XY.point.apply_symm_apply _

/-- The size of every separately bounded product test in a finite free volume. -/
def Products (β : ℝ) (Ω : Finset Site) (S : K → Finset Site) (X : Observable) (d : ℝ) : Prop :=
  ∀ g : K → Observable, (∀ k, Continuous (g k)) →
    (∀ k, DependsOn (g k) (S k : Set Site)) → (∀ k σ, |g k σ| ≤ 1) →
    |∫ σ, X σ * ∏ k, g k σ ∂(volumeLaw β Ω 0 (exterior 0)).toMeasure| ≤ d

namespace Layout

variable {A : ℝ} {B P U : Finset Site}
    (L : Layout β A Ω B P U D S T) (hβ : 0 ≤ β) (o : ↥Ω)
    {O : K → Finset Site} (g : Passage Ω D S T O)
    {X Y : Observable} {d : ℝ}

include L in
theorem output_subset : unionOf S ⊆ Ω := by
  intro x hx
  obtain ⟨k, hk⟩ := mem_unionOf.mp hx
  exact L.subset_arm k ((L.branch k).outer hk)

theorem separate_of_products (hf : Continuous X) (hs : DependsOn X (P : Set Site))
    (h : Products β Ω S X d) :
    Separate (L.channel hβ o) (induced β o Ω) (sample Ω X) d := by
  intro f hc hr hb
  let G := fun k => observeAngles Ω (f k)
  have hg (k : K) : Continuous (G k) := observe_continuous (hc k)
  have hm (k : K) : DependsOn (G k) (S k : Set Site) := observe_reads (hr k)
  have hp : P ⊆ Ω := (L.family.observed none).trans (L.family.contains none)
  have hx : DependsOn (fun σ => X σ * ∏ k, G k σ) (Ω : Set Site) := by
    intro σ τ he
    refine congrArg₂ (· * ·) (hs fun _ hi => he _ (hp hi))
      (Finset.prod_congr rfl fun k _ => hm k fun i hi => ?_)
    exact he i (L.output_subset (mem_unionOf.mpr ⟨k, hi⟩))
  have hi := h G hg hm (fun k σ => hb k _)
  rw [← average_induced β o (Finset.Subset.refl Ω)
    (hf.fun_mul (continuous_finsetProd _ fun k _ => hg k)) hx] at hi
  change |average (induced β o Ω) (fun z => sample Ω X z * ∏ k, sample Ω (G k) z)| ≤ d at hi
  simpa only [G, sample_observe] using hi

include L g hβ o in
/-- A bound on separate tests implies a bound on an arbitrary joint test.
The cost is independent of the number of microscopic sites in a section. -/
theorem square (hd : 0 ≤ d) (hf : Continuous X) (hs : DependsOn X (P : Set Site))
    (hh : Continuous Y) (hu : DependsOn Y (unionOf S : Set Site)) (hb : ∀ σ, |Y σ| ≤ 1)
    (ht : Products β Ω S X d) :
    (∫ σ, X σ * Y σ ∂(volumeLaw β Ω 0 (exterior 0)).toMeasure)^2 ≤
      d * (A ^ 2) ^ Fintype.card K *
        (A ^ Fintype.card (Option K) * ∫ σ, |X σ| ∂(volumeLaw β B 0 (exterior 0)).toMeasure) := by
  have hB : B ⊆ Ω := L.family.contains none
  have hP : P ⊆ B := L.family.observed none
  have hx : DependsOn (fun σ => X σ * Y σ) (Ω : Set Site) :=
    fun ⦃_ _⦄ he => congrArg₂ (· * ·) (hs fun _ hi => he _ (hB (hP hi)))
      (hu fun _ hi => he _ (L.output_subset hi))
  have hX : DependsOn (fun σ => |X σ|) (B : Set Site) :=
    fun ⦃_ _⦄ he => congrArg abs (hs fun _ hi => he _ (hP hi))
  rw [← average_induced β o (Finset.Subset.refl Ω) (hf.fun_mul hh) hx,
    ← average_induced β o hB hf.abs hX]
  exact L.angular hβ o g hd (continuous_sample hf)
    (sample_depends (hP.trans hB) hs) (continuous_sample hh)
    (sample_depends L.output_subset hu) (fun _ => hb _)
    (L.separate_of_products hβ o hf hs ht)

end Layout

end Joint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
