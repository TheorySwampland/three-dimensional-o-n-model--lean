module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Rotated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Face.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Face.Sequence

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Face

open Filter MeasureTheory Critical NonGaussian StatisticalMechanics
open Stiffness.Markov (reindex level reindex_symm)
open Recovery.Plane (Realization face face_le)
open Recovery.Strong.Mesh (field)
open Recovery.Plane.Embedding (lattice lattice_real realVector)
open Letter.Packet.Field.Plane (zeroRecord)
open Outside (turn turn_level)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure Ω} {π : ℕ → Ξ → Ω} {G : Ξ → Field 2} {τ : Field 2 → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing} {N h : ℕ → ℕ}

theorem tested {μ : FieldLaw 2}
    (q : Realization ρ ν.toMeasure μ π G (fun i => field S z (a i)))
    (hτ : MeasurePreserving τ μ.toMeasure μ.toMeasure)
    (q' : Realization ρ ν.toMeasure μ (fun i => reindex (turn (h i)).symm ∘ π i)
      (τ ∘ G) (fun i => field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hh : ∀ᶠ i in atTop, N i < h i)
    (y : Lp ℝ 2 μ.toMeasure) (hy : y ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure)
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ᵐ ω ∂μ.toMeasure, |y ω| ≤ C) :
    ∃ Y : Reading ρ μ π G N, ‖Y.magnetic‖ = ‖y‖ ∧
      (∀ i, DependsOn (Y.value i) (level 2 (h i : ℤ))) ∧
      ∀ i, ⇑((lattice q' (realVector y hy)).val i).val =ᵐ[ν.toMeasure] fun σ =>
        (Y.value i (reindex (turn (h i)) σ) : ℂ) := by
  obtain ⟨W,hm,hb',he,hs⟩ := lattice_real q' hν hS ha hl hn y hy hc hb
  let H (i : ℕ) := W i ∘ reindex (turn (h i)).symm
  let f := Lp.compMeasurePreservingₗᵢ ℝ τ hτ y

  have hlv (i : ℕ) : DependsOn (H i) (level 2 (h i : ℤ)) := by
    intro σ η hση
    refine CenterPlane.dependsOn_of_observed (hm i) fun x hx => hση ((turn (h i)).symm x) ?_
    exact (turn_level (h i) _).mp (by rw [Equiv.apply_symm_apply]; exact hx)
  have ho : ∀ᶠ i in atTop, DependsOn (H i) (box (N i) : Set Site)ᶜ := by
    filter_upwards [hh] with i hi
    refine (hlv i).mono fun x hx hx' => ?_
    simp only [Finset.mem_coe,box,Fintype.mem_piFinset,Finset.mem_Icc] at hx'
    have he' := (hx' 2).2
    change x 2 = (h i : ℤ) at hx
    rw [hx] at he'
    exact (Nat.not_le_of_lt hi) (Int.ofNat_le.mp he')
  have hfg : ⇑f ∘ G =ᵐ[ρ] ⇑y ∘ (τ ∘ G) :=
    q.field.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving y hτ)
  have hs' : Recovery.Separation.Transfer.Square ρ (fun n => H n ∘ π n) (⇑f ∘ G) := by
    refine ⟨(Lp.memLp f).comp_measurePreserving q.field,hs.varying,hs.limit.congr fun i =>
      integral_congr_ae ?_⟩
    filter_upwards [hfg] with ξ hξ
    exact congrArg (fun u => ((H i ∘ π i) ξ - u)^2) hξ.symm

  have hbH (n : ℕ) : Stress.Fixed.IsBoundedObservable (H n) :=
    ⟨((hm n).mono face_le le_rfl).comp (reindex (turn (h n)).symm).continuous.measurable,C,
      fun σ => hb' n (reindex (turn (h n)).symm σ)⟩
  refine ⟨⟨H,hbH,⟨C,fun n σ => hb' n (reindex (turn (h n)).symm σ)⟩,ho,f,hs'⟩,
    (Lp.compMeasurePreservingₗᵢ ℝ τ hτ).norm_map y,hlv,fun i => ?_⟩
  change ⇑((lattice q' (realVector y hy)).val i).val =ᵐ[ν.toMeasure] fun σ =>
    (W i (reindex (turn (h i)).symm (reindex (turn (h i)) σ)) : ℂ)
  simpa only [reindex_symm] using (he i).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Face
end
