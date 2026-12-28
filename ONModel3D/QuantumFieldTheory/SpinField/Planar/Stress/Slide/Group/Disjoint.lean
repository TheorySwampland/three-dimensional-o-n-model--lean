module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slide.Group.Split

/-!
# Preserving separation in a transverse motion

The normal coordinates stay fixed, so the selected arm stays
separated from every other arm during the whole translation.
The extra length is used only in bounding the containing cube.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell.Slide.Group

open Filter MeasureTheory NonGaussian Construction.WallGate
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation (Normal)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open scoped Topology
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)

variable {a b q : Arm} {n d t : ℕ} {k : Fin 3} {B : Arm → Block}
    {x y : Site} {u : ℤ}

theorem coord_distance (q : Arm) (h : coord q y + d ≤ coord q x) :
    (d : ℝ) ≤ ‖x - y‖ := by
  apply coordinate_distance q.1
  unfold coord at h
  split at h
  · exact le_trans (by omega) (le_abs_self _)
  · exact le_trans (by omega) (neg_le_abs _)

@[simp] theorem coord_zero (q : Arm) : coord q 0 = 0 := by simp [coord]

theorem coord_add (q : Arm) (hk : q.1 ≠ k) (t : ℕ) (x : Site) :
    coord q (Pi.single k (t : ℤ) + x) = coord q x := by
  simp [coord,hk]

theorem slide_site (hx : x ∈ (slide B a k t a).sites) :
    ∃ y ∈ (B a).sites, Pi.single k (t : ℤ) + y = x := by
  rw [slide_same,Block.move_sites] at hx
  exact Finset.mem_image.mp hx

theorem slide_rest (hb : b ≠ a) (hx : x ∈ (slide B a k t b).sites) :
    x ∈ (B b).sites := by
  rwa [slide_other hb] at hx

theorem Split.moving_high (H : Split n d a q u B) (hk : q.1 ≠ k)
    (hx : x ∈ (slide B a k t a).sites) : u + 2*d ≤ coord q x := by
  obtain ⟨y,hy,rfl⟩ := slide_site hx
  rw [coord_add q hk]
  exact H.right y hy

theorem Split.slide_spaced (H : Split n d a q u B) (hk : q.1 ≠ k)
    (hsize : ∀ x ∈ (B a).sites, |x k| ≤ (n : ℤ))
    (ht : 10 * n ≤ t ∧ t ≤ 11 * n) : Spaced n d (slide B a k t) := by
  have hsep (b : Arm) (hb : b ≠ a) (x : Site) (hx : x ∈ (slide B a k t a).sites)
      (y : Site) (hy : y ∈ (slide B a k t b).sites) : (d : ℝ) ≤ ‖x - y‖ := by
    have hlo := H.left b hb y (slide_rest hb hy)
    have hhi := H.moving_high hk hx
    apply coord_distance q
    omega
  constructor
  · intro b x hx
    by_cases hb : b = a
    · subst b
      obtain ⟨y,hy,rfl⟩ := slide_site hx
      have hy' := abs_le.mp (hsize y hy)
      rw [box_mem_iff]
      intro l
      rw [Pi.add_apply]
      by_cases he : l = k
      · subst l
        rw [Pi.single_eq_same]
        omega
      rw [Pi.single_eq_of_ne he,zero_add]
      exact (box_mem_iff _ _).mp (H.spaced.inside a hy) l
    · exact H.spaced.inside b (slide_rest hb hx)
  · intro b c hbc x hx y hy
    by_cases hb : b = a
    · subst b
      exact hsep c hbc.symm x hx y hy
    by_cases hc : c = a
    · subst c
      rw [norm_sub_rev]
      exact hsep b hb y hy x hx
    exact H.spaced.apart hbc x (slide_rest hb hx) y (slide_rest hc hy)
  · intro b x hx
    by_cases hb : b = a
    · subst b
      have hh := H.moving_high hk hx
      have hc := H.center
      apply coord_distance q
      rw [coord_zero]
      omega
    exact H.spaced.origin b x (slide_rest hb hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell.Slide.Group
end
