module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Tip.Piece
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Series
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Split the moving end of the actual source tube by the horizontal
coordinate in the sphere. Read the middle first, then successive
bands towards both contacts, keeping the far test unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Tip

open Real Set
open Loop (patch)
open Loop.Pressure (band)
open Loop.Ratio (radius)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Sweep (magnify)
open scoped ENNReal

def tube (z : ℝ × ℝ) (a b : ℝ) := magnify (orbit z) (Physical.arc a b (radius z))

def remote (z : ℝ × ℝ) (h d : ℝ) :=
  magnify (orbit z) (Physical.arc 0 (π+π/2-d) (radius z) \ closure (Physical.arc (-d) h (radius z)))

def front (z : ℝ × ℝ) (h d q : ℝ) :=
  tube z 0 h ∪ (tube z (-d) h ∩ {w | q < -(Biarc.stereo w 2)})

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ξ : H} {M : Set ℂ → VonNeumannAlgebra H} {z : ℝ × ℝ} {h d q : ℝ}

def middle (ξ : H) (M : Set ℂ → VonNeumannAlgebra H) (h d q : ℝ) (z : ℝ × ℝ) :=
  chargeAt ξ (M (tube z 0 h)) (M (front z h d (2*q))) (M (remote z h d))

def shell (ξ : H) (M : Set ℂ → VonNeumannAlgebra H) (h d q : ℝ) (z : ℝ × ℝ) :=
  chargeAt ξ (M (front z h d (2*q))) (M (front z h d q)) (M (remote z h d))

def terminal (ξ : H) (M : Set ℂ → VonNeumannAlgebra H) (h d q : ℝ) (z : ℝ × ℝ) :=
  chargeAt ξ (M (front z h d q)) (M (tube z (-d) h)) (M (remote z h d))

theorem front_anti (z : ℝ × ℝ) (h d : ℝ) : Antitone (front z h d) :=
  fun _ _ hab => union_subset_union Subset.rfl
    (inter_subset_inter_right _ (fun _ hz => lt_of_le_of_lt hab hz))

theorem front_tube (hd : 0 ≤ d) : front z h d q ⊆ tube z (-d) h :=
  union_subset (image_mono (UniqueCFT.Entropy.Sweep.ArcLoop.mono (neg_nonpos.mpr hd) le_rfl))
    inter_subset_left

theorem tube_remote (m : Seamless M) (hz : z ∈ patch) :
    Apart (M (tube z (-d) h)) (M (remote z h d)) := by
  refine (m.placed (orbit_pos hz)).planar.locality (A := Physical.arc (-d) h (radius z))
    (B := Physical.arc 0 (π+π/2-d) (radius z) \ closure (Physical.arc (-d) h (radius z))) ?_
  exact Set.disjoint_left.mpr fun _ h h' => h'.2 (subset_closure h)

theorem next_band (q : ℝ) (j : ℕ) : 2 * band q (j+1) = band q j := by
  rw [band,band,pow_succ]
  ring

theorem split_front (v : Vacuum ξ) (m : Seamless M) (hz : z ∈ patch)
    (hh : h ∈ Ioc 0 (π/2)) (hd : d ∈ Icc 0 h) (hq : 0 < q) (n : ℕ) :
    piece ξ (placed M (orbit z)) (radius z) h d ≤ middle ξ M h d q z +
      (∑ j ∈ Finset.range n, shell ξ M h d (band q j) z) +
      terminal ξ M h d (2 * band q n) z := by
  let P (j : ℕ) := M (front z h d (2 * band q j))
  have hm (j : ℕ) : P j ≤ P (j+1) := by
    refine m.planar.isotone (front_anti _ _ _ ?_)
    rw [next_band]
    have hp : 0 < band q j := by unfold band; positivity
    linarith only [hp]
  have ha : M (tube z 0 h) ≤ P 0 := m.planar.isotone subset_union_left
  have ht : P n ≤ M (tube z (-d) h) := m.planar.isotone (front_tube hd.1)
  have hx := tube_remote (h := h) (d := d) m hz
  have he := hx.mono ht le_rfl
  have hi : M (tube z 0 h) ≤ P n := m.planar.isotone subset_union_left
  rw [piece_charge (m.placed (orbit_pos hz)) (ratio_mem hz) hh hd]
  refine (chargeAt_subadditive v.unit hx hi ht).trans
    (add_le_add ?_ le_rfl)
  refine (chargeAt_subadditive v.unit he ha (monotone_nat_of_le_succ hm (Nat.zero_le n))).trans
    (add_le_add ?_ ((partition (P := P) (n := n) v he (fun j _ => hm j)).trans ?_))
  · simp only [P,band,pow_zero,mul_one,middle,le_refl]
  refine Finset.sum_le_sum fun j _ => ?_
  unfold P shell
  rw [next_band]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Tip
end
