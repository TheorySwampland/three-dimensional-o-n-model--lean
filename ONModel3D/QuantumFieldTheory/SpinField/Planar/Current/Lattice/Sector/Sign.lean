module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Follow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Functional.Vacuum

/-!
# Symmetries of the letters

Each color reflection multiplies a letter by a sign. The tangential
mirror moves the sites and changes the sign of every bond orthogonal to
it. Both statements are exact on the lattice.

-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector

open Critical NonGaussian MeasureTheory Filter
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Odd
open Shell (mirror mirror_nonneg)
open StatisticalMechanics.PhaseDiagram (rotateConfig)
open QFTInfra.LatticeMaximalCorrelation (shift axisReflection)
open Displacement.Fold (both pair side window scale top offset M skew)
open Displacement.Posterior (Local)
open Displacement.Report.Projection renaming turn → recolor
open scoped Topology

open Critical.Interaction hiding radius
open Scaling
open QFTInfra.Foundation
open Stress (position)
open Stress.Fixed.Construction.Response (mesh mesh_val)
open Stress.Fixed.Gap.Screen.Flow (atom BoundedPrediction)
open Lattice.Bound (Base base)
open PointSplitting (atom_cross)
open Functional (Word word)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing} {m a b : ℕ}
  {η : ℝ} {r h : ℕ → ℕ} {A : ℕ → ℝ}

/-- Every word lists finitely many labels and points. -/
theorem exists_letters (w : Word) : ∃ (n : ℕ) (l : Fin n → Base) (y : Config 2 n),
    w = word l y := by
  induction w using Quotient.inductionOn with
  | h L =>
    refine ⟨L.length, fun i => (L.get i).1, fun i => (L.get i).2, ?_⟩
    change (L : Multiset _) = Finset.univ.val.map fun i => L.get i
    rw [Fin.univ_val_map, List.ofFn_get]

/-- The sign of a letter under the reflection of color j. -/
def colorSign (j : Fin 2) : Base → ℝ
  | .inl i => if i = j then -1 else 1
  | .inr _ => -1

/-- The sign of a letter under the tangential mirror. -/
def planeSign (b : Base) : ℝ := if b = .inr 0 then -1 else 1

theorem cross_turn (j : Fin 2) (σ : SpinConfiguration 2) (x y : Site) :
    PointSplitting.cross (recolor j σ x) (recolor j σ y) = -PointSplitting.cross (σ x) (σ y) := by
  have h (u : Site) (k : Fin 2) : (recolor j σ u).val k =
      if k = j then -(σ u).val k else (σ u).val k := Report.Projection.turn_apply j k σ u
  change (recolor j σ x).val (0 : Fin 2) * (recolor j σ y).val (1 : Fin 2) -
    (recolor j σ x).val (1 : Fin 2) * (recolor j σ y).val (0 : Fin 2) =
      -((σ x).val (0 : Fin 2) * (σ y).val (1 : Fin 2) -
        (σ x).val (1 : Fin 2) * (σ y).val (0 : Fin 2))
  rw [h, h, h, h]
  fin_cases j
  · simp only [Fin.zero_eta, ite_true, one_ne_zero, ite_false]
    ring
  · simp only [Fin.mk_one, ite_true, zero_ne_one, ite_false]
    ring

theorem slot_turn (z : Spacing → Spacing) (n : ℕ) (b : Base) (j : Fin 2)
    (σ : SpinConfiguration 2) : slot z n b (recolor j σ) = colorSign j b * slot z n b σ := by
  have ha (i : Fin 3) (σ : SpinConfiguration 2) : atom i (recolor j σ) = -atom i σ := by
    rw [atom_cross, atom_cross, cross_turn]
    ring
  cases b with
  | inl i =>
    rw [slot_spin]
    change (z (mesh n)).val * (recolor j σ 0).val i = _ * ((z (mesh n)).val * (σ 0).val i)
    rw [Report.Projection.turn_apply, colorSign]
    split <;> ring
  | inr i =>
    rw [slot_bond, colorSign]
    split
    · change 1 / 2 * ((mesh n).val⁻¹ ^ 2 * atom 0 (recolor j σ) + (mesh n).val⁻¹ ^ 2 *
        atom 0 (recolor j fun u => σ (-Pi.single 0 1 + u))) = -1 * (1 / 2 *
          ((mesh n).val⁻¹ ^ 2 * atom 0 σ + (mesh n).val⁻¹ ^ 2 *
            atom 0 fun u => σ (-Pi.single 0 1 + u)))
      rw [ha, ha]
      ring
    · change (mesh n).val⁻¹ ^ 2 * atom i (recolor j σ) = -1 * ((mesh n).val⁻¹ ^ 2 * atom i σ)
      rw [ha]
      ring

theorem letters_turn (z : Spacing → Spacing) (n : ℕ) (l : Fin m → Base) (y : Fin m → Site)
    (j : Fin 2) (σ : SpinConfiguration 2) :
    letters z n l y (recolor j σ) = (∏ i, colorSign j (l i)) * letters z n l y σ := by
  change (∏ i, slot z n (l i) (recolor j fun u => σ (y i + u))) =
    _ * ∏ i, slot z n (l i) fun u => σ (y i + u)
  simp only [slot_turn, Finset.prod_mul_distrib]

theorem mirror_unit : M (Pi.single 0 1) = -Pi.single 0 1 := by
  funext k
  rw [Displacement.Fold.M_apply]
  by_cases hk : k = 0
  · subst k; simp
  · simp [hk]

theorem slot_mirror (z : Spacing → Spacing) (n : ℕ) (b : Base) (x : Site)
    (σ : SpinConfiguration 2) :
    shift x (slot z n b) (σ ∘ M) = planeSign b * shift (M x) (slot z n b) σ := by
  have hM (u v : Site) : M (u + v) = M u + M v := (Parity.axial 0).add u v
  have h0 : M 0 = 0 := by funext k; simp [Displacement.Fold.M_apply]
  cases b with
  | inl i =>
    rw [slot_spin]
    change (z (mesh n)).val * (σ (M (x + 0))).val i =
      _ * ((z (mesh n)).val * (σ (M x + 0)).val i)
    simp [planeSign]
  | inr i =>
    rw [slot_bond]
    by_cases hi : i = 0
    · subst i
      rw [ite_eq_left rfl]
      let c := (mesh n).val⁻¹ ^ 2
      change 1 / 2 * (c * atom 0 (fun u => σ (M (x + u))) +
        c * atom 0 fun u => σ (M (x + (-Pi.single 0 1 + u)))) = planeSign (.inr 0) *
          (1 / 2 * (c * atom 0 (fun u => σ (M x + u)) +
            c * atom 0 fun u => σ (M x + (-Pi.single 0 1 + u))))
      simp only [atom_cross, hM, h0, mirror_unit, add_zero, neg_add_cancel, planeSign, ite_true]
      have hn : M (-Pi.single 0 1) = Pi.single 0 1 := by
        rw [← mirror_unit, Displacement.Fold.M_M]
      rw [hn, add_neg_cancel, add_zero, PointSplitting.cross_comm (σ (M x)),
        PointSplitting.cross_comm (σ (M x + Pi.single 0 1))]
      ring
    · rw [ite_eq_right hi]
      have hu : M (Pi.single i 1) = Pi.single i 1 := by
        funext k
        rw [Displacement.Fold.M_apply]
        by_cases hk : k = 0
        · subst k
          simp [Ne.symm hi]
        · simp [hk]
      change (mesh n).val⁻¹ ^ 2 * atom i (fun u => σ (M (x + u))) =
        planeSign (.inr i) * ((mesh n).val⁻¹ ^ 2 * atom i fun u => σ (M x + u))
      simp only [atom_cross, hM, h0, hu, planeSign]
      simp [hi]

theorem letters_mirror (z : Spacing → Spacing) (n : ℕ) (l : Fin m → Base) (y : Fin m → Site)
    (σ : SpinConfiguration 2) : letters z n l y (σ ∘ M) =
      (∏ i, planeSign (l i)) * letters z n l (fun i => M (y i)) σ := by
  rw [letters_apply, letters_apply, Finset.prod_apply, Finset.prod_apply,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => slot_mirror z n (l i) (y i) σ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector
end
