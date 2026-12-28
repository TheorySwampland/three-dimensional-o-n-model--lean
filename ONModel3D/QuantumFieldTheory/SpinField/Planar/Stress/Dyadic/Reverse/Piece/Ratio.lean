module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Reverse.Piece.Law
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A continuous version of the conditional density of a deletion in a
region where some other bonds may have been removed already. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse.Piece

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open MeasureTheory Filter NonGaussian WallGate
open scoped Topology

open WallGate.Door

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {D J K : Finset LatticeBond}
  {A B S I : Finset Site} {F G : Observable} {M δ : ℝ}

def Exterior (I : Finset Site) (F : Observable) : Prop :=
  ∀ σ η, F (fillRegion I σ η) = F σ

theorem Exterior.of_support (hd : Disjoint I S) (h : DependsOn F (S : Set Site)) :
    Exterior I F :=
  fun _ _ => h fun _ hx => dite_eq_right (Finset.disjoint_left.mp hd.symm hx)

theorem Exterior.mul (hf : Exterior I F) (hg : Exterior I G) :
    Exterior I (fun σ => F σ * G σ) :=
  fun σ η => congrArg₂ (· * ·) (hf σ η) (hg σ η)

theorem Exterior.tilt (h : ∀ e ∈ D, e.1 ∉ I ∧ target e ∉ I) :
    Exterior I (Door.tilt D) := by
  intro σ η
  simp only [Door.tilt, bondTilt_apply]
  refine congrArg Real.exp (congrArg Neg.neg (Finset.sum_congr rfl fun e he => ?_))
  rw [bondValue_apply, bondValue_apply, fillRegion, fillRegion,
    dite_eq_right (h _ he).1, dite_eq_right (h _ he).2]

structure Ratio (ν : ProbabilityMeasure (SpinConfiguration 2)) (D K : Finset LatticeBond)
    (I S : Finset Site) (v : Observable) : Prop where
  cont : Continuous v
  support : DependsOn v (S : Set Site)
  identity : ∀ F : Observable, Continuous F → Exterior I F →
    cut ν (D ∪ K) F = cut ν D (fun σ => F σ * v σ)

private theorem positive (I : Finset Site) (D : Finset LatticeBond) (σ : SpinConfiguration 2) :
    0 < gibbsAverage I (tilt D) σ :=
  mass_pos (updateLaw betaChi I σ) D

private theorem local_cont (I : Finset Site) (D : Finset LatticeBond) :
    Continuous (gibbsAverage I (tilt D)) :=
  continuous_update_reading betaChi I ⟨_, continuous_tilt D⟩

private theorem local_support (h : ∀ e ∈ D, e.1 ∈ neighborhood I ∧ target e ∈ neighborhood I) :
    DependsOn (gibbsAverage I (tilt D)) (↑(neighborhood I \ I) : Set Site) := by
  simpa only [Finset.union_self] using
    gibbsAverage_dependsOn (continuous_tilt D).measurable (tilt_depends h) I

private theorem conditional (hν : IsFreeBoundaryState betaChi ν)
    {L R : Finset LatticeBond} (hD : D = L ∪ R) (hd : Disjoint L R)
    (hm : Disjoint L K) (hr : Exterior I (tilt R))
    (hf : Continuous F) (he : Exterior I F)
    {v : Observable} (hv : Continuous v) (hex : Exterior I v)
    (h : ∀ σ, gibbsAverage I (tilt L) σ * v σ = gibbsAverage I (tilt (L ∪ K)) σ) :
    cut ν D (fun σ => F σ * tilt K σ) = cut ν D (fun σ => F σ * v σ) := by
  have h₁ := integral_gibbsAverage_mul (free_isGibbs hν)
    (.of_continuous (continuous_tilt (L ∪ K))) (.of_continuous (hf.fun_mul (continuous_tilt R)))
    (he.mul hr)
  have h₂ := integral_gibbsAverage_mul (free_isGibbs hν)
    (.of_continuous (continuous_tilt L))
    (.of_continuous (hv.fun_mul (hf.fun_mul (continuous_tilt R)))) (hex.mul (he.mul hr))
  rw [cut_eq, cut_eq]
  apply congrArg (· / _)
  calc
    _ = ∫ σ, tilt (L ∪ K) σ * (F σ * tilt R σ) ∂ν.toMeasure := by
      refine integral_congr_ae (ae_of_all _ fun σ => ?_)
      dsimp only
      rw [hD, tilt_union hd, tilt_union hm]
      ring
    _ = ∫ σ, tilt L σ * (v σ * (F σ * tilt R σ)) ∂ν.toMeasure := by
      rw [← h₁, ← h₂]
      exact integral_congr_ae (ae_of_all _ fun σ => by dsimp only; rw [← h σ, mul_assoc])
    _ = _ := by
      refine integral_congr_ae (ae_of_all _ fun σ => ?_)
      dsimp only
      rw [hD, tilt_union hd]
      ring

/-- The normalized deletion is read on the exterior boundary of I even
when an arbitrary subset of the incident bonds had been removed. -/
theorem exists_ratio (hν : IsFreeBoundaryState betaChi ν) (hd : Disjoint D K)
    (hK : ∀ e ∈ K, e.1 ∈ I ∧ target e ∈ I) :
    ∃ v, Ratio ν D K I (neighborhood I \ I) v := by
  let L := D ∩ incidentBonds I
  let R := D \ incidentBonds I
  have hD : D = L ∪ R := by
    ext e
    simp only [L, R, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have h₁ : Disjoint L R := Finset.disjoint_left.mpr fun _ hl hr =>
    (Finset.mem_sdiff.mp hr).2 (Finset.mem_inter.mp hl).2
  have h₂ : Disjoint L K := Disjoint.mono_left Finset.inter_subset_left hd
  have hR : Exterior I (tilt R) := Exterior.tilt fun _ he =>
    not_or.mp (mt mem_incident.mpr (Finset.mem_sdiff.mp he).2)
  have hL (e) (he : e ∈ L) : e.1 ∈ neighborhood I ∧ target e ∈ neighborhood I :=
    endpoints_mem (Finset.mem_inter.mp he).2
  have hLK (e) (he : e ∈ L ∪ K) : e.1 ∈ neighborhood I ∧ target e ∈ neighborhood I := by
    rcases Finset.mem_union.mp he with he | he
    · exact hL _ he
    · exact ⟨Finset.mem_union_left _ (hK _ he).1, Finset.mem_union_left _ (hK _ he).2⟩

  let v := fun σ => gibbsAverage I (tilt (L ∪ K)) σ / gibbsAverage I (tilt L) σ
  have hv : Continuous v := (local_cont _ _).div (local_cont _ _) fun σ => (positive _ _ σ).ne'
  have hs : DependsOn v (↑(neighborhood I \ I) : Set Site) :=
    fun _ _ he => congrArg₂ (· / ·) (local_support hLK he) (local_support hL he)
  have hex : Exterior I v := Exterior.of_support
    (Finset.disjoint_left.mpr fun _ ha hb => (Finset.mem_sdiff.mp hb).2 ha) hs
  refine ⟨fun σ => v σ / cut ν D (tilt K), hv.div_const _,
    fun _ _ he => congrArg (· / _) (hs he), ?_⟩
  intro F hf he
  have hu := conditional hν hD h₁ h₂ hR hf he hv hex
    (fun σ => mul_div_cancel₀ _ (positive _ _ σ).ne')
  rw [insert_tilt ν hd] at hu
  simp only [← mul_div_assoc, cut_div]
  exact (eq_div_iff (cut_tilt_pos ν hd).ne').mpr hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse.Piece
end
