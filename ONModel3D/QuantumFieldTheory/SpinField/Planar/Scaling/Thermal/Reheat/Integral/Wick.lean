module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Integral.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Component
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Four.Free

/-! Keep the individual pair distances in the magnetic comparison.
A constant bound at the smallest distance would lose integrability
on partial diagonals of a high-order table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Integral

open Critical Filter MeasureTheory NonGaussian Pairing Harmonic
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Foundation (Config)
open Length (Band)

variable {n : ℕ} {B : ℝ}

private theorem compare {C D : Fin n → Fin n → ℝ} (hC : ∀ i j, 0 ≤ C i j)
    (hD : ∀ i j, 0 ≤ D i j) (h : ∀ i j, i ≠ j → C i j ≤ D i j) (s : Finset (Fin n)) :
    pairSum C s ≤ pairSum D s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    have hi := s.min'_mem hs
    rw [pairSum_step _ hi s.min'_le,pairSum_step D hi s.min'_le]
    exact Finset.sum_le_sum fun j hj => mul_le_mul
      (h _ j (Finset.mem_erase.mp hj).1.symm) (ih _ (erase_pair_ssubset hi j))
      (pairSum_nonneg hC _) (hD _ _)

theorem wick (β : Band) (t : Spacing) (l : Fin n → Fin 2) (x : Fin n → Site)
    (D : Fin n → Fin n → ℝ) (hD : ∀ i j, 0 ≤ D i j)
    (h : ∀ i j, i ≠ j → t.val ^ 2 * twoPoint (XY.freeState β) (x j - x i) ≤ D i j) :
    |t.val ^ n * spinMoment (XY.freeState β) l x| ≤ pairSum D Finset.univ := by
  have hi := Length.input β
  rw [abs_of_nonneg (mul_nonneg (pow_nonneg t.property.le _) (hi.positive n l x)),
    ← Heat.Component.reading_eq]
  let T := Finset.univ.image x
  let c (i : Fin n) (y : Site) := if y = x i then t.val else (0:ℝ)
  have hc (i) (y) (_ : y ∈ T) : 0 ≤ c i y := by unfold c; split; exact t.property.le; exact le_rfl
  have he (i : Fin n) (σ : SpinConfiguration 2) (j : Fin (2 : ℕ+)) :
      weightedSpin T (c i) σ j = t.val * (σ (x i)).val j := by
    have hx : x i ∈ T := Finset.mem_image_of_mem x (Finset.mem_univ i)
    simp [weightedSpin_apply,c,ite_mul,hx]
  let A := sameColor l (weightedPair (XY.freeState β) T c)
  have hn (i j) : 0 ≤ A i j := by
    unfold A sameColor
    split
    · exact weightedPair_nonneg hi.positive hc _ _
    exact le_rfl
  have hd (i j) (hij : i ≠ j) : A i j ≤ D i j := by
    unfold A sameColor
    split
    · simp only [weightedPair,he,mul_mul_mul_comm t.val _ t.val _,integral_const_mul,
        hi.symmetric.coordinate_pair hi.reflected.stationary]
      norm_num
      have hu := h i j hij
      change t.val ^ 2 * spinTwoPoint (XY.freeState β) (x j - x i) ≤ D i j at hu
      nlinarith only [hu,hD i j]
    exact hD i j
  have hw := weighted_le_sameColor hi.symmetric hi.positive
    (Bridge.freeState_opposite (Length.in_band β.property).1.le) hc l Finset.univ
  refine le_trans (le_of_eq ?_) (hw.trans (compare hn hD hd _))
  exact integral_congr_ae (Eventually.of_forall fun σ =>
    Finset.prod_congr rfl fun i _ => (he i σ (l i)).symm)

def sample (β : Band) (a z : Spacing) (l : Fin n → Fin 2) (x : Config 2 n) : ℝ :=
  z.val ^ n * spinMoment (XY.freeState β) l (Collision.cell a ∘ x)

theorem bound {S : LatticeFamily} {P : FieldLaw 2} {η c C : ℝ}
    {a z : ℕ → Spacing} {b : ℕ → Band} (h : Realization S b a z P) (hS : IsRawField S)
    (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C) :
    ∃ B > (0:ℝ), ∀ᶠ i in atTop, ∀ n : ℕ, ∀ (l : Fin n → Fin 2) (x : Config 2 n),
      Function.Injective x → |sample (b i) (a i) (z i) l x| ≤ pairs (edge B) Finset.univ x := by
  obtain ⟨B,hB,hh⟩ := grid h hS hg hη hc hC
  refine ⟨B,hB,?_⟩
  filter_upwards [hh] with i hi n l x hx
  exact wick (b i) (z i) l (Collision.cell (a i) ∘ x)
    (fun k j => edge B (x k,x j)) (by intros; unfold edge; positivity)
    (fun k j hkj => hi _ _ (hx.ne hkj))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Integral
