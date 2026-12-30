module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward.Screen.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward.Screen.Predict
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward.Test.Full

/-! One finite randomization of the two magnetic letters works
simultaneously for every finite part of the remote record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward

open Filter MeasureTheory
open Wall (Pair vacuum)
open Wall.Separation Wall.Separation.Patch
open Equator.Window Ramp
open Ramp.White (Sample same)
open NonGaussian (betaChi)
open Recovery.Relay.Label
open Thermal.Infrared.Panel.Coupling (spins)
open Recovery.Cell (information information_le measurable_local)
open Recovery.Block.Compact (Joint)
open Recovery.Block.Variation (project)
open StatisticalMechanics
open UniqueCFT.Entropy (cmi)
open scoped Classical Topology

namespace Screen

variable {ν : ProbabilityMeasure Patch.Spin} {X d : ℝ} {U : Ramp.Panel}
    {A B D : Set Site} {I J : Type} {u : Patch.Spin → I} {v : Patch.Spin → J}
    {f : Output U × Patch.Spin → ℝ}
    {Y : Set Site} {P K : Finset Site} {N : ℕ}
    [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]

def Screens (ν : ProbabilityMeasure Patch.Spin) (P K : Finset Site) (Y : Set Site)
    (U : Ramp.Panel) (X d : ℝ) : Prop :=
  ∀ C : Finset Site, (C : Set Site) ⊆ Y →
    cmi (White.H ν X) (truth C) (truth K ∪ U.read) (truth P) ≤ d^2/8

abbrev Code (I J : Type) (N : ℕ) := I × J → Fin (N+1)

theorem finite_report (hν : IsFreeBoundaryState betaChi ν) (hd : 0 < d) (hd' : d ≤ 1)
    (hP : Disjoint Y (P : Set Site)) (hK : Disjoint Y (K : Set Site))
    (hU : (U.support : Set Site) ⊆ A ∪ B) (hc : Screens ν P K Y U X d)
    (hD : (↑(P ∪ K) : Set Site) ∪ Y ⊆ D)
    (hu : Accurate A (B ∪ D) u d) (hv : Accurate B (A ∪ D) v d)
    (hN : 0 < N) (he : (Fintype.card (I × J):ℝ) * (1/N * 2) ≤ d) :
    ∃ y : I × J → Code I J N → ℝ,
      (∀ k s, y k s ∈ Set.Icc (0:ℝ) 1) ∧ (∀ k, ∑ s, y k s = 1) ∧
        Forecast (P ∪ K : Finset Site) K Y (fun s σ => y (u σ,v σ) s) (8*d) := by
  let key σ := (u σ,v σ)
  have hk : Measurable key := (hu.1.mono (information_le _) le_rfl).prodMk
    (hv.1.mono (information_le _) le_rfl)
  obtain ⟨σ⟩ := nonempty_of_isProbabilityMeasure vacuum
  have : Nonempty (I × J) := ⟨key σ⟩
  have hex : Nonempty (Compress.Scheme (model A U X u v) (Code I J N) d) := by
    convert Compress.quantize (model A U X u v) hN he using 2
  obtain ⟨a⟩ := hex
  refine ⟨a.weight,a.unit,a.total,?_⟩
  intro C hC
  have h₁ : Disjoint C (P ∪ K) := Finset.disjoint_left.mpr fun _ hx hy =>
    (Finset.mem_union.mp hy).elim (Set.disjoint_left.mp hP (hC hx)) (Set.disjoint_left.mp hK (hC hx))
  have h₂ : Disjoint C K :=
    Finset.disjoint_left.mpr fun _ hx => Set.disjoint_left.mp hK (hC hx)
  have hp : Compress.Predicts (observation ν X U) (P ∪ K : Finset Site) K C d :=
    prediction hν h₁ h₂ hd hd' (X := X) (U := U)
      (by rw [cmi_extend_base]; exact hc C hC)
  have hm : Compress.Models (observation ν X U) ((↑(P ∪ K) : Set Site) ∪ C)
      key (model A U X u v) (d+d) :=
    fun f hf hb hf' => models hν X hU hu hv f hf hb fun w =>
      (hf' w).mono ((Set.union_subset_union Set.Subset.rfl hC).trans hD)
  rw [show 8*d = 2*(d+(d+d)+d) by ring]
  have hi : (K : Set Site) ⊆ (↑(P ∪ K) : Set Site) :=
    Finset.coe_subset.mpr Finset.subset_union_right
  intro T _ _ _ g hg hgy
  exact a.oracle (key := key) hk hi hm hp g hg hgy

end Screen

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward
end
