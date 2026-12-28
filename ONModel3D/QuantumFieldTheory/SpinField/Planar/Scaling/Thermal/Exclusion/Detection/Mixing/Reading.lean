module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Mark

/-! A crossing query reads finitely many bond bits. Summing over
its admissible tables makes its probability a continuous function of
the spins, even when the query includes all preceding inspections. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Delete.Bond (restrict measurable_restrict Sample Local chance critical)
open Stress.Fixed.Gap
open Arm (BondState window)
open NonGaussian (betaChi)
open XY.Current (internalBonds internal_mono)
open scoped Classical

variable {A D : Finset Site} {E F : Set Sample}

/-- Only the bond table in A is used, with no test on the spins. -/
def Internal (A : Finset Site) (E : Set Sample) : Prop :=
  ∀ ω ξ : Sample, restrict A ω = restrict A ξ → (ω ∈ E ↔ ξ ∈ E)

theorem Internal.mono (h : Internal A E) (ha : A ⊆ D) : Internal D E := by
  intro ω ξ he
  apply h
  funext i e
  exact congrFun (congrFun he i) ⟨e.val,internal_mono ha e.property⟩

theorem Internal.table (h : Internal A E) :
    E = restrict A ⁻¹' (restrict A '' E) := by
  ext ω
  exact ⟨fun he => Set.mem_image_of_mem _ he,fun ⟨ξ,hξ,he⟩ => (h ξ ω he).mp hξ⟩

theorem Internal.local (h : Internal A E) : Local ↑A E := by
  rw [h.table]
  exact Delete.Bond.local_restrict _

theorem internal_three (t L : ℕ) (i : Fin 2) : Internal (window t L) (three t L i) := by
  intro ω ξ he
  rw [three,Set.mem_preimage,Set.mem_preimage,he]

theorem internal_past (r : Inspection) (j : ℕ) (i : Fin 2)
    (ha : ∀ k < j, window (r.t k) (r.L k) ⊆ A) : Internal A (r.past i j) := by
  intro ω ξ he
  rw [Inspection.mem_past,Inspection.mem_past]
  exact forall_congr' fun k => forall_congr' fun hk =>
    (internal_three _ _ _).mono (ha k hk) ω ξ he

theorem Internal.continuous (h : Internal A E) :
    Continuous (chance (fun _ => betaChi) E) := by
  let S := Finset.univ.filter fun ω : BondState A => ω ∈ restrict A '' E
  let event (ω : BondState A) := restrict A ⁻¹' {ω}
  have he : E = ⋃ ω ∈ S, event ω := by
    conv_lhs => rw [h.table]
    ext ξ
    simp [event,S]
  have hd : Set.PairwiseDisjoint ↑S event := by
    intro x _ y _ hxy
    exact Set.disjoint_left.mpr fun ξ hx hy => hxy
      ((show restrict A ξ = x from hx).symm.trans (show restrict A ξ = y from hy))
  have hm (ω : BondState A) (_ : ω ∈ S) : MeasurableSet (event ω) :=
    measurable_restrict A (measurableSet_singleton _)
  have hfun : chance (fun _ => betaChi) E = fun σ => ∑ ω ∈ S, Arm.kernel ω σ := by
    funext σ
    change (Delete.Bond.kernel (fun _ => betaChi) σ).real E = _
    rw [he,measureReal_biUnion_finset hd hm]
    exact Finset.sum_congr rfl fun ω _ => critical σ ω
  rw [hfun]
  exact continuous_finsetSum _ fun ω _ => Arm.continuous_kernel ω

def Internal.read (h : Internal A E) : Wall.Observable :=
  ⟨_,h.continuous⟩

theorem Internal.depends (h : Internal A E) : DependsOn h.read (A : Set Site) :=
  h.local.chance_depends _

theorem Internal.mem (h : Internal A E) (σ : SpinConfiguration 2) :
    h.read σ ∈ Set.Icc (0:ℝ) 1 :=
  ⟨Delete.Bond.chance_nonneg ..,Delete.Bond.chance_le ..⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing
