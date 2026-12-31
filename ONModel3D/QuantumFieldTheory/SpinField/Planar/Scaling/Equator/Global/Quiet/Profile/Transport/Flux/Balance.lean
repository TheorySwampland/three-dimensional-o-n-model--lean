module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Flux.Contraction
import Mathlib.Tactic.Abel

/-! Exact decomposition into the point-centered translation
of the original frame and two annular remainders. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Mesh
open Selection.Observation.Estimate.Discrete (Raw vector tensor diff)
open Selection.Observation.Estimate.Discrete.Common
open Displacement (step)
open Response (mesh mesh_val)
open Selection.Speed (spacing)
open QFTInfra.LatticeMaximalCorrelation (shift)
open OrderedPhase.Wick (axisDerivative)
open Insertion (Frame)
open Rigid.Special.WallFilter
open Real (exp)

variable {F : Frame} {n : ℕ} {i : Fin 3} {u K : ℝ} {U : Raw}

open Rigid.Special.WallFilter.Lattice (pair pair_sum diff_support)

def volumeFlux (F : Frame) (s : Stream i) (n : ℕ) :=
  ∑ j, pair (3*n) (volumeValue F s n j) (F.defect j)

def changeFlux (F : Frame) (u : ℝ) (s : Stream i) (n : ℕ) :=
  ∑ j, Count.layer (Count.inner (exp F.t) u) (change F u s n j) (F.defect j)

def differenceFlux (F : Frame) (u : ℝ) (s : Stream i) (n : ℕ) (U : Raw) :=
  ∑ j, ∑ l, Count.layer (Count.inner (exp F.t) u)
    (discrepancy F s n l j) (Count.corrected (spacing F.t) U F.A l j)

theorem volume_pair (h : Aligned F u n) (s : Stream i)
    (hV : F.V = vector (spacing F.t) U) :
    (∑ j, ∑ l, pair (3*n+1) (diff (spacing F.t) l (volumeValue F s n j))
      (Count.corrected (spacing F.t) U F.A l j)) = -volumeFlux F s n := by
  have hd := Count.corrected_divergence (spacing F.t) U F.A
  have hr : (spacing F.t).val⁻¹ = exp F.t := by simp [spacing,Real.exp_neg]
  rw [hr,← hV] at hd
  have he : F.defect = Count.divergence (spacing F.t).val⁻¹
      (Count.corrected (spacing F.t) U F.A) := by rw [hr,hd]; rfl
  rw [volumeFlux,he,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Count.divergence,Rigid.Special.WallFilter.Lattice.pair_sum,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Count.pair_gradient (spacing F.t) (fun _ ha => volume_zero s h.index ha F j),neg_neg]

theorem change_flux (h : Aligned F u n) (s : Stream i) :
    changeFlux F u s n = volumeFlux F s n + F.translation u i := by
  let g (j : Fin 3) (a : Site) := F.clip u a * (Pi.single i 1 : Point 2) j
  have hg (j) (a) (ha : a ∉ box (F.extent u)) : g j a = 0 := by
    unfold g
    rw [(F.clip_cut h.pos).support _ ha,zero_mul]
  have he (j : Fin 3) : Count.layer (Count.inner (exp F.t) u) (change F u s n j) (F.defect j) =
      pair (3*n) (volumeValue F s n j) (F.defect j) - pair (F.extent u) (g j) (F.defect j) :=
    (Count.pair_gap (hg j) (fun _ ha => volume_zero s h.index ha F j)
      (fun _ ha => sub_eq_zero.mp (change_support h s j ha)) _).symm
  simp only [changeFlux,he,Finset.sum_sub_distrib,volumeFlux,Frame.translation]
  rw [sub_eq_add_neg]
  congr 2
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [g]
  intro j _ hj
  simp [g,Pi.single_eq_of_ne hj,pair]

theorem difference_flux (h : Aligned F u n) (s : Stream i)
    (hV : F.V = vector (spacing F.t) U) (hU : ∀ σ, (U σ).IsSymm) :
    differenceFlux F u s n U = (ratio (spacing F.t) n)⁻¹ • s.read n U + volumeFlux F s n := by
  rw [← smooth_contraction F s n hU,← sub_neg_eq_add,← volume_pair h s hV,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hw (a : Site) (ha : a ∉ box (3*n)) : volumeValue F s n j a = 0 :=
    volume_zero s h.index ha F j
  exact (Count.pair_gap (diff_support (spacing F.t) l hw le_rfl)
    (fun _ ha => smooth_zero s h.index ha F l j)
    (fun _ ha => sub_eq_zero.mp (discrepancy_support h s l j ha)) _).symm

theorem translation_balance (h : Aligned F u n)
    (hV : F.V = vector (spacing F.t) U) (hU : ∀ σ, (U σ).IsSymm) (i : Fin 3) :
    translation F n i U - F.translation u i =
      differenceFlux F u (stream i) n U - changeFlux F u (stream i) n := by
  rw [translation,difference_flux h _ hV hU,change_flux h]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
