module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.PairFamily
import Mathlib.Logic.Equiv.Basic

/-! All orthogonal planes of a family have the same curvature, and the sum of
their curvatures bounds the growth of the layers. The last section states the
case of 426 planes, continuity/smooth-charge.md, lines 125–139. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge

open MeasureTheory LeeYang PhaseDiagram Filter
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ} {r : ℕ}

section Permutation

variable {T : Type} [AddCommGroup T] [Fintype T]

theorem mean_rotated (β : ℝ) (p : Site →+ T) (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N)
    (F : (T → Spin N) → ℝ) :
    mean (action β p) (fun σ => F (rotateLayer (fun _ => U) σ)) = mean (action β p) F := by
  have ha (σ : T → Spin N) : action β p (rotateLayer (fun _ => U) σ) = action β p σ := by
    unfold action torusEnergy
    simp only [rotateLayer_apply, U.inner_map_map]
  unfold mean
  congr 1
  rw [← (rotateLayer_preserving fun _ : T => U).integral_comp
    (rotateLayer fun _ => U).measurableEmbedding (fun σ => F σ * Real.exp (action β p σ))]
  simp only [ha]

theorem exists_permutation {i j a b : Fin N} (hij : i ≠ j) (hab : a ≠ b) :
    ∃ π : Equiv.Perm (Fin N), π i = a ∧ π j = b := by
  let σ := Equiv.swap i a
  have h1 : σ i = a := Equiv.swap_apply_left i a
  have h2 : σ j ≠ a := fun h => hij (σ.injective (h1.trans h.symm))
  refine ⟨σ.trans (Equiv.swap (σ j) b), ?_, ?_⟩
  · rw [Equiv.trans_apply, h1, Equiv.swap_apply_of_ne_of_ne h2.symm hab]
  · rw [Equiv.trans_apply, Equiv.swap_apply_left]

/-- All planes of two coordinates have the same curvature. -/
theorem torusCurvature_plane (β : ℝ) (p : Site →+ T) {i j a b : Fin N} (hij : i ≠ j) (hab : a ≠ b)
    (t : T × Fin 3 → ℝ) : torusCurvature β p a b t = torusCurvature β p i j t := by
  obtain ⟨π, hi, hj⟩ := exists_permutation hij hab
  let U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π
  have hU (x : SpinSpace N) (c : Fin N) : U x (π c) = x c := by
    rw [LinearIsometryEquiv.piLpCongrLeft_apply]
    change x (π.symm (π c)) = x c
    rw [π.symm_apply_apply]
  have h1 (σ : T → Spin N) : cost Prod.fst (target p) (fun _ => β) a b t
      (rotateLayer (fun _ => U) σ) = cost Prod.fst (target p) (fun _ => β) i j t σ := by
    unfold cost contact
    simp only [rotateLayer_apply, ← hi, ← hj, hU]
  have h2 (σ : T → Spin N) : flow Prod.fst (target p) (fun _ => β) a b t
      (rotateLayer (fun _ => U) σ) = flow Prod.fst (target p) (fun _ => β) i j t σ := by
    unfold flow wedge
    simp only [rotateLayer_apply, ← hi, ← hj, hU]
  rw [torusCurvature, curvature, ← mean_rotated β p U (cost _ _ _ _ _ _),
    ← mean_rotated β p U (fun σ => (flow _ _ _ _ _ _ σ)^2)]
  simp only [h1, h2]
  rfl

end Permutation

/-- The curvature of the common table of `r` planes bounds the growth of the
layers. -/
theorem curvature_pairs_le (hN : 2 * r ≤ N.val) (hβ : 0 ≤ β) {i j : Fin N} (hij : i ≠ j) (M m : ℕ)
    [NeZero M] (h : ZMod M × ZMod M → ℝ) :
    (r : ℝ) / 2 * torusCurvature β (prismMap (m+2) M) i j (lateralTable h) ≤
      Real.log (cycle (prior (ZMod M × ZMod M) N)
        (layerKernel β (fun _ => (pairs r hN).turn) h (sectionPotential N β M)) m) -
      Real.log (cycle (prior (ZMod M × ZMod M) N)
        (layerKernel β (fun _ => (pairs r hN).turn) 0 (sectionPotential N β M)) m) := by
  have hc := Plane.torus_sum_curvature_le (pairFamily r hN) hβ (prismMap (m+2) M)
    (fun _ => lateralTable h) i
  rw [pairRatio_prism hN hβ M m h] at hc
  refine le_trans (le_of_eq ?_) hc
  rw [Finset.sum_congr rfl fun l _ => torusCurvature_plane β (prismMap (m+2) M) hij
    ((pairFamily r hN).ne l) (lateralTable h), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

section Large

/-- The plane of two consecutive coordinates. -/
def family (hN : 852 ≤ N.val) : Plane.Family N (Fin 426) := pairFamily 426 hN

/-- A sum over the paired coordinates. -/
theorem sum_paired (hN : 852 ≤ N.val) {g : Fin N → ℝ} (hg : ∀ c : Fin N, ¬c.val < 852 → g c = 0) :
    ∑ c, g c = ∑ l, (g ((family hN).first l) + g ((family hN).second l)) :=
  sum_pairs (r := 426) hN hg

theorem planes_first (hN : 852 ≤ N.val) (l : Fin 426) (x : SpinSpace N) :
    (planes hN).turn.op x ((family hN).first l) = -x ((family hN).second l) :=
  pairs_first (r := 426) hN l x

theorem planes_second (hN : 852 ≤ N.val) (l : Fin 426) (x : SpinSpace N) :
    (planes hN).turn.op x ((family hN).second l) = x ((family hN).first l) :=
  pairs_second (r := 426) hN l x

theorem planes_outside (hN : 852 ≤ N.val) {c : Fin N} (hc : ¬c.val < 852) (x : SpinSpace N) :
    (planes hN).turn.op x c = 0 :=
  pairs_outside (r := 426) hN hc x

theorem planes_link (hN : 852 ≤ N.val) (t : ℂ) (s u : Spin N) :
    (planes hN).turn.link t s.val u.val - (⟪s.val, u.val⟫_ℝ : ℂ) =
      ∑ l, ((Complex.cosh t - 1) * (contact ((family hN).first l) ((family hN).second l) s u : ℂ) +
        Complex.I * Complex.sinh t * (wedge ((family hN).first l) ((family hN).second l) s u : ℂ)) :=
  pairs_link (r := 426) hN t s u

theorem familyRatio_prism (hN : 852 ≤ N.val) (hβ : 0 ≤ β) (M m : ℕ) [NeZero M]
    (h : ZMod M × ZMod M → ℝ) :
    Real.log (Plane.familyRatio (family hN) Prod.fst (target (prismMap (m+2) M)) (fun _ => β)
      (action β (prismMap (m+2) M)) fun _ => lateralTable h) =
      Real.log (cycle (prior (ZMod M × ZMod M) N)
        (layerKernel β (fun _ => (planes hN).turn) h (sectionPotential N β M)) m) -
      Real.log (cycle (prior (ZMod M × ZMod M) N)
        (layerKernel β (fun _ => (planes hN).turn) 0 (sectionPotential N β M)) m) :=
  pairRatio_prism (r := 426) hN hβ M m h

/-- The curvature of the common table of 426 planes bounds the growth of the
layers. -/
theorem curvature_cycle_le (hN : 852 ≤ N.val) (hβ : 0 ≤ β) {i j : Fin N} (hij : i ≠ j) (M m : ℕ)
    [NeZero M] (h : ZMod M × ZMod M → ℝ) :
    213 * torusCurvature β (prismMap (m+2) M) i j (lateralTable h) ≤
      Real.log (cycle (prior (ZMod M × ZMod M) N)
        (layerKernel β (fun _ => (planes hN).turn) h (sectionPotential N β M)) m) -
      Real.log (cycle (prior (ZMod M × ZMod M) N)
        (layerKernel β (fun _ => (planes hN).turn) 0 (sectionPotential N β M)) m) := by
  refine le_trans (le_of_eq ?_) (curvature_pairs_le (r := 426) hN hβ hij M m h)
  norm_num

end Large

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge
end
