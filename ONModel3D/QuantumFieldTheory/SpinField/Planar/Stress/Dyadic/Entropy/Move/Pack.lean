module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Entropy.Move.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell

/-! # Moving and reflecting separated groups of deleted bonds -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse

open Critical NonGaussian Filter MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal IsLocalL2 IsReflectionPositiveState shift translate)
open scoped Topology

namespace Move

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open WallGate

variable {K : Type} {L J n m R : ℕ} {D : K → Finset LatticeBond} {A : K → Finset Site}
    {v : Site} {h : ℤ} {N : Normal} {ν : ProbabilityMeasure (SpinConfiguration 2)}

def moved (D : K → Finset LatticeBond) (v : Site) (k : K) : Finset LatticeBond :=
  Door.push (Door.shift_mapsBonds v) (D k)

def copyBonds (D : K → Finset LatticeBond) (hc : Cubic N) (h : ℤ) :
    K ⊕ K → Finset LatticeBond :=
  Sum.elim D (fun k => Door.push (hc.maps h) (D k))

def copySites (A : K → Finset Site) (N : Normal) (h : ℤ) : K ⊕ K → Finset Site :=
  Sum.elim A (fun k => (A k).image (N.mirror h))

theorem word_move [Fintype K] (hν : IsFreeBoundaryState betaChi ν) (D : K → Finset LatticeBond)
    (v : Site) (σ : SpinConfiguration 2) :
    word ν (moved D v) σ = shift v (word ν D) σ := by
  change (∏ k, Door.factor ν (moved D v k) σ) = ∏ k, Door.factor ν (D k) (QFTInfra.LatticeMaximalCorrelation.translate v σ)
  exact Finset.prod_congr rfl fun k _ => (Door.factor_translate hν v (D k) σ).symm

theorem word_copy [Fintype K] (hν : IsFreeBoundaryState betaChi ν) (D : K → Finset LatticeBond)
    (hc : Cubic N) (h : ℤ) (σ : SpinConfiguration 2) :
    word ν (copyBonds D hc h) σ = word ν D σ * word ν D (σ ∘ N.mirror h) := by
  unfold word
  rw [Fintype.prod_sum_type]
  refine congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun k _ => ?_)
  exact (Door.factor_push (hc.maps h) (N.mirror_isometry h).injective
    (N.mirror_preserving (Threshold.reflected hν).1 h) (D k) σ).symm

theorem Pack.shift (hp : Pack L J n m D A) (hv : v ∈ box (R*n)) :
    Pack (L+R) J n m (moved D v) (fun k => (A k).image (v+·)) := by
  refine ⟨fun k => Door.push_endpoints (Door.shift_mapsBonds v) (hp.endpoints k),?_,
    fun k => (preserves_shift v).flat (hp.flat k),?_⟩
  · intro k x hx
    obtain ⟨y,hy0,rfl⟩ := Finset.mem_image.mp hx
    rw [mem_box_norm, add_mul, Nat.cast_add, add_comm ((L*n:ℕ):ℝ)]
    exact (norm_add_le v y).trans
      (add_le_add (mem_box_norm.mp hv) (mem_box_norm.mp (hp.inside k hy0)))
  · intro i j hij x hx y hy
    obtain ⟨x,hx0,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y,hy0,rfl⟩ := Finset.mem_image.mp hy
    rw [add_sub_add_left_eq_sub]
    exact hp.apart hij x hx0 y hy0

theorem mirror_in_box {x : Site} (hx : x ∈ box (L*n)) (N : Normal)
    (hh : |h| ≤ ((R*n : ℕ) : ℤ)) : N.mirror h x ∈ box ((L+R)*n) := by
  rw [mem_box_norm, ← dist_zero_right, add_mul, Nat.cast_add]
  refine (dist_triangle _ (N.mirror h 0) 0).trans (add_le_add ?_ ?_)
  · rw [(N.mirror_isometry h).dist_eq, dist_zero_right]
    exact mem_box_norm.mp hx
  · rw [N.mirror_eq, map_zero, zero_smul, sub_zero, add_zero, N.dist_zsmul_v]
    exact_mod_cast hh

theorem across_mirror (N : Normal) {x y : Site}
    (hs : (h + m ≤ N.ht x ∧ h + m ≤ N.ht y) ∨
      (N.ht x ≤ h - m ∧ N.ht y ≤ h - m)) :
    (m : ℝ) ≤ ‖x - N.mirror h y‖ := by
  have hh := N.ht_bound x (N.mirror h y)
  rw [N.ht_mirror, dist_eq_norm] at hh
  have he : 2 * (m:ℤ) ≤ |N.ht x - (2*h - N.ht y)| := by
    rcases hs with hs|hs
    · exact le_trans (by omega) (le_abs_self _)
    · exact le_trans (by omega) (neg_le_abs _)
  have he' : 2 * (m:ℝ) ≤ |(N.ht x : ℝ) - ((2*h - N.ht y : ℤ) : ℝ)| := by
    exact_mod_cast he
  linarith only [he',hh]

theorem Pack.copies (hp : Pack L J n m D A) (hc : Cubic N) (hh : |h| ≤ ((R*n:ℕ):ℤ))
    (hs : (∀ k, ∀ x ∈ A k, h + m ≤ N.ht x) ∨ (∀ k, ∀ x ∈ A k, N.ht x ≤ h - m)) :
    Pack (L+R) J n m (copyBonds D hc h) (copySites A N h) := by
  have hd (i j : K) (x : Site) (hx : x ∈ A i) (y : Site) (hy : y ∈ A j) :
      (m : ℝ) ≤ ‖x - N.mirror h y‖ := by
    apply across_mirror N (h := h)
    exact hs.imp (fun H => ⟨H _ _ hx,H _ _ hy⟩) fun H => ⟨H _ _ hx,H _ _ hy⟩
  constructor
  · rintro (k|k)
    · exact hp.endpoints k
    · exact Door.push_endpoints (hc.maps h) (hp.endpoints k)
  · rintro (k|k) x hx
    · apply mem_box_norm.mpr
      exact (mem_box_norm.mp (hp.inside k hx)).trans
        (Nat.cast_le.mpr (Nat.mul_le_mul_right n (Nat.le_add_right L R)))
    · obtain ⟨y,hy0,rfl⟩ := Finset.mem_image.mp (show x ∈ (A k).image (N.mirror h) from hx)
      exact mirror_in_box (hp.inside k hy0) N hh
  · rintro (k|k)
    · exact hp.flat k
    · exact (hc.preserves h).flat (hp.flat k)
  · rintro (i|i) (j|j) hij x hx y hy
    · exact hp.apart (fun he => hij (congrArg Sum.inl he)) x hx y hy
    · obtain ⟨y,hy0,rfl⟩ := Finset.mem_image.mp (show y ∈ (A j).image (N.mirror h) from hy)
      exact hd i j x hx y hy0
    · obtain ⟨x,hx0,rfl⟩ := Finset.mem_image.mp (show x ∈ (A i).image (N.mirror h) from hx)
      rw [norm_sub_rev]
      exact hd j i y hy x hx0
    · obtain ⟨x,hx0,rfl⟩ := Finset.mem_image.mp (show x ∈ (A i).image (N.mirror h) from hx)
      obtain ⟨y,hy0,rfl⟩ := Finset.mem_image.mp (show y ∈ (A j).image (N.mirror h) from hy)
      rw [← dist_eq_norm, (N.mirror_isometry h).dist_eq, dist_eq_norm]
      exact hp.apart (fun he => hij (congrArg Sum.inr he)) x hx0 y hy0

end Move

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse
end
