module

public import ONModel3D.StatisticalMechanics.Cylinder.Radial.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Route.Weight
import ONModel3D.StatisticalMechanics.Cylinder.Ghost.Interaction
import Mathlib.Tactic

/-! Sum the mass and all incident edge energies in a translated cube.
The unit interaction counts each neighbour with its multiplicity, so
the calculation includes loops and coincident directions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Route

open Sign (interaction interaction_symm interaction_nonneg)
open FixedCenter.Large.Spectrum (step)

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]

def vertex (h : ℝ) (p : Site →+ T) (m : T → ℝ) (M : T → T → ℝ) (w : T → ℝ) (a : T) :=
  h * m a * w a ^ 2 + ∑ b, interaction 1 p b a * ((w a - w b)^2 * M a b)

def energy (h : ℝ) (p : Site →+ T) (m : T → ℝ) (M : T → T → ℝ) (w : T → ℝ)
    (H : ℕ) (i : T) :=
  ∑ u ∈ box H, vertex h p m M w (i + p u)

variable {β h : ℝ} {m : T → ℝ} {M : T → T → ℝ} {p : Site →+ T} {H : ℕ} {i a b : T}

omit [Fintype T] in
private theorem sides_nonneg (hM : ∀ i j, 0 ≤ M i j) (p : Site →+ T) (w : T → ℝ) (a b : T) :
    0 ≤ interaction 1 p b a * ((w a - w b)^2 * M a b) :=
  mul_nonneg (interaction_nonneg zero_le_one ..) (mul_nonneg (sq_nonneg _) (hM a b))

private theorem vertex_nonneg (hh : 0 < h) (hm : ∀ i, 0 ≤ m i) (hM : ∀ i j, 0 ≤ M i j)
    (p : Site →+ T) (w : T → ℝ) (i : T) : 0 ≤ vertex h p m M w i :=
  add_nonneg (mul_nonneg (mul_nonneg hh.le (hm i)) (sq_nonneg _))
    (Finset.sum_nonneg fun b _ => sides_nonneg hM p w i b)

theorem energy_nonneg (hh : 0 < h) (hm : ∀ i, 0 ≤ m i) (hM : ∀ i j, 0 ≤ M i j)
    (p : Site →+ T) (w : T → ℝ) (H : ℕ) (i : T) : 0 ≤ energy h p m M w H i :=
  Finset.sum_nonneg fun _ _ => vertex_nonneg hh hm hM p w _

private theorem vertex_le (hh : 0 < h) (hm : ∀ i, 0 ≤ m i) (hM : ∀ i j, 0 ≤ M i j)
    (w : T → ℝ) (ha : a ∈ (box H).image (fun u => i + p u)) :
    vertex h p m M w a ≤ energy h p m M w H i := by
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
  exact Finset.single_le_sum (f := fun u => vertex h p m M w (i + p u))
    (fun _ _ => vertex_nonneg hh hm hM p w _) hu

theorem mass_le (hh : 0 < h) (hm : ∀ i, 0 ≤ m i) (hM : ∀ i j, 0 ≤ M i j)
    (w : T → ℝ) (ha : a ∈ (box H).image (fun u => i + p u)) :
    h * m a * w a ^ 2 ≤ energy h p m M w H i :=
  (le_add_of_nonneg_right (Finset.sum_nonneg fun b _ => sides_nonneg hM p w a b)).trans
    (vertex_le hh hm hM w ha)

theorem edge_le (hβ : 0 < β) (hh : 0 < h) (hm : ∀ i, 0 ≤ m i) (hM : ∀ i j, 0 ≤ M i j)
    (w : T → ℝ) (ha : a ∈ (box H).image (fun u => i + p u))
    (hab : 0 < interaction β p a b) :
    (w a - w b)^2 * M a b ≤ energy h p m M w H i := by
  have hp : 1 ≤ interaction 1 p b a := by
    rw [interaction_symm]
    apply le_of_mul_le_mul_left _ hβ
    rw [mul_one]
    refine (edge hβ p a b hab).trans_eq ?_
    simp only [interaction, Finset.mul_sum, mul_add, mul_ite, mul_one, mul_zero]
  refine le_trans ?_ (vertex_le hh hm hM w ha)
  refine le_add_of_nonneg_of_le (mul_nonneg (mul_nonneg hh.le (hm a)) (sq_nonneg _)) ?_
  exact (le_mul_of_one_le_left (mul_nonneg (sq_nonneg _) (hM a b)) hp).trans
    (Finset.single_le_sum (fun k _ => sides_nonneg hM p w a k) (Finset.mem_univ b))

private theorem vertex_sum (h : ℝ) (m : T → ℝ) (hs : ∀ i j, M i j = M j i)
    (p : Site →+ T) (w : T → ℝ) :
    ∑ i, vertex h p m M w i =
      h * (∑ i, m i * w i ^ 2) + 2 * ∑ i, ∑ j : Fin 3,
        M i (i + step p j) * (w i - w (i + step p j)) ^ 2 := by
  have he := Ghost.sum_interaction 1 p (fun i j => (w i - w j)^2 * M i j)
  rw [one_mul] at he
  unfold vertex
  rw [Finset.sum_add_distrib, he, Finset.mul_sum, Finset.mul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => mul_assoc ..)
    (Finset.sum_congr rfl fun i _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hs _ i]
  unfold step
  ring

private theorem vertex_sum_le (hβ : 0 < β) (hh : 0 < h) (hm : ∀ i, 0 ≤ m i)
    (hM : ∀ i j, 0 ≤ M i j) (hs : ∀ i j, M i j = M j i) (p : Site →+ T) (w : T → ℝ) :
    ∑ i, vertex h p m M w i ≤ (1 + 2/β) * Radial.energy β h p m M w := by
  let X := h * ∑ i, m i * w i ^ 2
  let Y := ∑ i, ∑ j : Fin 3, M i (i + step p j) * (w i - w (i + step p j)) ^ 2
  have hx : 0 ≤ X := mul_nonneg hh.le
    (Finset.sum_nonneg fun i _ => mul_nonneg (hm i) (sq_nonneg _))
  have hy : 0 ≤ Y := Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun _ _ => mul_nonneg (hM i _) (sq_nonneg _)
  rw [vertex_sum h m hs]
  change X + 2*Y ≤ (1 + 2/β) * (X + β*Y)
  rw [add_mul, one_mul, mul_add, ← mul_assoc (2/β) β, div_mul_cancel₀ _ hβ.ne']
  linarith only [mul_nonneg (by positivity : 0 ≤ 2/β) hx, mul_nonneg hβ.le hy]

theorem energy_sum (hβ : 0 < β) (hh : 0 < h) (hm : ∀ i, 0 ≤ m i)
    (hM : ∀ i j, 0 ≤ M i j) (hs : ∀ i j, M i j = M j i)
    (p : Site →+ T) (w : T → ℝ) (H : ℕ) :
    ∑ i, energy h p m M w H i ≤
      (box H).card * (1 + 2/β) * Radial.energy β h p m M w := by
  have he (u : Site) : ∑ i, vertex h p m M w (i + p u) = ∑ i, vertex h p m M w i :=
    Equiv.sum_comp (Equiv.addRight (p u)) (vertex h p m M w)
  unfold energy
  rw [Finset.sum_comm, mul_assoc]
  simp only [he, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (vertex_sum_le hβ hh hm hM hs p w) (Nat.cast_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Route
end
