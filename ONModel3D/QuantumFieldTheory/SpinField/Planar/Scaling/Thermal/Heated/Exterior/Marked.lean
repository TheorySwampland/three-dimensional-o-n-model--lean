module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Word
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell

/-! Marked moments away from the support boundary share the same limit on two meshes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior

open Critical Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation
open StatisticalMechanics StatisticalMechanics.PhaseDiagram Stress.Fixed
open scoped Topology

variable {ν : Bond.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {u v : ℕ → ℕ} {hu : ∀ i, 0 < u i} {hv : ∀ i, 0 < v i}
    {k n M : ℕ} {X : Config 2 (k+k)} {Y : Config 2 n}

open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)
open Dose.Forest (thermal)
open Reheat.Reconstruction (ends)
open Heat.Sign (coefficient)

variable {x : ℕ → Fin n → LatticeBond} {d : Fin n → Fin 3}

theorem marks.inside (hx : marks u hu x Y d) (hb : ∀ j, ‖Y j‖ < (M:ℝ)+1) :
    ∀ᶠ i in atTop, ∀ j, x i j ∈ incidentBonds (box ((M+1)*u i)) := by
  refine eventually_all.mpr fun j => ?_
  filter_upwards [(tendsto_pi_nhds.mp hx.2 j).norm.eventually_le_const (hb j)] with i hi
  change ‖latticePoint (reciprocal (u i) (hu i)).val (x i j).1‖ ≤ (M:ℝ)+1 at hi
  rw [norm_sample_site,reciprocal] at hi
  refine mem_incident.mpr (.inl (mem_box_norm.mpr ?_))
  simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_comm _ (u i : ℝ)] using
    (inv_mul_le_iff₀ (Nat.cast_pos.mpr (hu i))).mp hi

theorem marks.outside (hx : marks u hu x Y d) (hs : StrictMono u)
    {j : Fin n} (hb : (M:ℝ)+1 < ‖Y j‖) :
    ∀ᶠ i in atTop, x i j ∉ incidentBonds (box ((M+1)*u i)) := by
  have hl : Tendsto (fun i => (M:ℝ)+1 + (u i : ℝ)⁻¹) atTop (𝓝 ((M:ℝ)+1)) := by
    simpa only [add_zero] using! (vanishing_reciprocal hs hu).const_add ((M:ℝ)+1)
  filter_upwards [hl.eventually_lt (tendsto_pi_nhds.mp hx.2 j).norm hb] with i hi he
  have h := mem_box_norm.mp (Finset.mem_product.mp (Pressure.incident_subset _ he)).1
  change (M:ℝ)+1 + (u i : ℝ)⁻¹ < ‖latticePoint (reciprocal (u i) (hu i)).val (x i j).1‖ at hi
  rw [norm_sample_site,reciprocal] at hi
  apply hi.not_ge
  refine ((inv_mul_le_iff₀ (Nat.cast_pos.mpr (hu i))).mpr (h.trans_eq ?_))
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_add,
    mul_inv_cancel₀ (show (u i : ℝ) ≠ 0 from (Nat.cast_pos.mpr (hu i)).ne'),mul_comm (u i : ℝ)]

theorem outside_limit (ν : Bond.State) (S : LatticeFamily) (p : RealTest) (hs : StrictMono u)
    (X : Config 2 (k+k)) (hx : marks u hu x Y d) {j : Fin n} (hb : (M:ℝ)+1 < ‖Y j‖) :
    Tendsto (fun i => mixed ν S p M (u i) (hu i) X (x i)) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hx.outside hs hb] with i hi
  have hz (σ : SpinConfiguration 2) :
      ∏ l, thermal ν (Unit.T ν) (M+1) (u i) (x i l) σ = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (by simp [thermal,hi])
  simp only [mixed,hz,zero_mul,integral_zero]

theorem inside_limit (hν : IsFreeBoundaryState betaChi ν) (hs : StrictMono u)
    (hx : marks u hu x Y d) (hb : ∀ j, ‖Y j‖ < (M:ℝ)+1)
    {c : (Fin (k+k) → Fin 2) → ℝ}
    (hc : ∀ l, ∀ z, Centers u hu z (Sum.elim Y X) →
      Tendsto (scoreAt ν z (slot ν S p u hu d l)) atTop (𝓝 (c l))) :
    Tendsto (fun i => mixed ν S p M (u i) (hu i) X (x i)) atTop
      (𝓝 (∑ l, coefficient (ends k) l * c l)) := by
  refine (tendsto_finsetSum Finset.univ (fun l _ =>
    (hc l _ (hx.center hs X)).const_mul (coefficient (ends k) l))).congr' ?_
  filter_upwards [hx.inside hb] with i hi
  exact (mixed_eq hν S p hu X i (hx.1 i) hi).symm

theorem separated (hν : IsFreeBoundaryState betaChi ν) (hs : StrictMono u) (ht : StrictMono v)
    (hj : Joint ν hS p u hu v hv) (he : Prepared ν hS p u hu v hv)
    (hm : Spins ν hS p u hu v hv) : Separated ν S p u hu v hv := by
  intro M k X hi _ n Y hy hc hb d
  by_cases ha : ∀ j, ‖Y j‖ < (M:ℝ)+1
  · choose c hl hr using component_products hν hs ht hj he hm hi hy hc d
    exact ⟨_,fun _ hx => inside_limit hν hs hx ha hl, fun _ hx => inside_limit hν ht hx ha hr⟩
  obtain ⟨j,hj'⟩ := not_forall.mp ha
  have hj' := not_lt.mp hj'
  have ho := lt_of_le_of_ne hj' (hb j).symm
  exact ⟨0,fun _ hx => outside_limit ν S p hs X hx ho, fun _ hx => outside_limit ν S p ht X hx ho⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior
end
