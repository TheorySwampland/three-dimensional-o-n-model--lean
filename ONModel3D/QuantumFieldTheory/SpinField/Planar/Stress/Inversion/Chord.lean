module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Inversion.Induction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Chord

/-! The signed high-mode test follows from a single angular law for
the squared distance between two magnetic diameters. The radial
coefficient is arbitrary, and need not have a limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology

namespace Inversion

open Filter Matrix Geometry ScalarStressKernel

open Conservation (Word frame frame_time frame_twice distinct_pair Permutes)
open Insertion.Radial (axisTime)
open Shear (diameter Direction shellPair)

variable {G : ScalarStressKernel 2 (Fin 2)} {K : Kernel 2} {Δ h : ℝ}
    {k n : ℕ} {l : Fin n → Fin 2 ⊕ Tensor} {y : Config 2 n}


open Fixed (contraction)
open Shear (chordSquare)

variable {ι : Type} [Fintype ι] {u : ι → Direction} {c : ι → ℝ}

theorem dyad_contract (x y : Point 2) :
    contraction (vecMulVec x x) (vecMulVec y y) = (x ⬝ᵥ y) ^ 2 := by
  simp only [contraction, vecMulVec_apply, pow_two, dotProduct, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem Cancels.angle (hc : Cancels u c) (y : Point 2) :
    (∑ i, c i * (1 - ((u i).val ⬝ᵥ y) ^ 2)) = 0 := by
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hc.1, ← dyad_contract,
    hc.2, sub_zero]

theorem weighted_chord (K : Kernel 2) (h : ℝ) (hc : Cancels u c) :
    (∑ i, ∑ j, c i * c j * chordSquare K h (u i).val (u j).val) =
      -2 * shellNorm K u c h := by
  let f (i j : ι) := shellPair K h (u i).val (u j).val
  have hd (g : ι → ℝ) : (∑ i, ∑ j, c i * c j * g i) = 0 := by
    simp only [← Finset.sum_mul, ← Finset.mul_sum, hc.1, mul_zero, zero_mul, Finset.sum_const_zero]
  have hd' (g : ι → ℝ) : (∑ i, ∑ j, c i * c j * g j) = 0 := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hc.1, zero_mul, Finset.sum_const_zero]
  have hsym : (∑ i, ∑ j, c i * c j * f j i) = ∑ i, ∑ j, c i * c j * f i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm (c j)]
  simp only [chordSquare, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hd (fun i => f i i), hd' (fun i => f i i), hsym]
  change 0 + 0 - shellNorm K u c h - shellNorm K u c h = _
  ring

def ChordLaw (K : Kernel 2) : Prop :=
  ∃ a : ℝ → ℝ, ∀ u v : Direction,
    Tendsto (fun h => chordSquare K h u.val v.val / h ^ 6 -
      a h * (1 - (u.val ⬝ᵥ v.val) ^ 2)) (𝓝[>] 0) (𝓝 0)

theorem shell_limit_of_chord {α : Type*} {l : Filter α} {r a : α → ℝ}
    (ha : ∀ u v : Direction,
      Tendsto (fun j => chordSquare K (r j) u.val v.val / (r j) ^ 6 -
        a j * (1 - (u.val ⬝ᵥ v.val) ^ 2)) l (𝓝 0)) (hc : Cancels u c) :
    Tendsto (fun j => shellNorm K u c (r j) / (r j) ^ 6) l (𝓝 0) := by
  let f (h : α) (i j : ι) := c i * c j * (chordSquare K (r h) (u i).val (u j).val / (r h) ^ 6 -
      a h * (1 - ((u i).val ⬝ᵥ (u j).val) ^ 2))
  have hl : Tendsto (fun h => ∑ i, ∑ j, f h i j) l (𝓝 0) := by
    simpa only [mul_zero, Finset.sum_const_zero] using
      (tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun j _ =>
        (ha (u i) (u j)).const_mul (c i * c j))
  have hn (h : α) :
      (∑ i, ∑ j, c i * c j * (a h * (1 - ((u i).val ⬝ᵥ (u j).val) ^ 2))) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    refine Eq.trans ?_ (show c j * a h * (∑ i, c i * (1 - ((u i).val ⬝ᵥ (u j).val) ^ 2)) = 0 by
      rw [hc.angle, mul_zero])
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have ht := hl.div_const (-2)
  rw [zero_div] at ht
  apply ht.congr
  intro h
  simp only [f, mul_sub (c _ * c _), Finset.sum_sub_distrib, hn, sub_zero, ← mul_div_assoc,
    ← Finset.sum_div, weighted_chord K (r h) hc]
  ring

theorem highModes_of_chord (ha : ChordLaw K) : HighModes K := by
  obtain ⟨_, ha⟩ := ha
  intro ι _ u c hc
  exact shell_limit_of_chord (r := id) ha hc

end Inversion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
