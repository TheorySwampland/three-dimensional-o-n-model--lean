module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Signal.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Signal.Powers.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Signal.Uniform

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Signal

open Critical Filter MeasureTheory NonGaussian Stress QFTInfra.Foundation
open Stress.Fixed (Observable IsBoundedObservable)
open Stress.Multiple.Expansion.Window (Block Table)
open Equator.Rigid (normalizedLaw axialUnit)
open Recovery.Strong.Mesh (field)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {Q : FieldLaw 2}
    {a : ℕ → Spacing} {X : ℕ → Observable} {B R : ℝ} {m : ℕ}
    {f : Fin m → RealTest}

def term (f : Fin m → RealTest) (l : Fin m → Fin 2) {d : ℕ} (j : Index m d) : Block :=
  ⟨j.1.val, l ∘ j.2, f ∘ j.2⟩

private theorem cost {d : ℕ} (c : Index m d → ℝ) {L : ℝ} (hL : 1 ≤ L)
    (k : Fin m → ℝ) (hk : ∀ j, |k j| ≤ L) :
    ‖fun j => c j * monomial j k‖ ≤ L^d * ‖c‖ := by
  have hL' := zero_le_one.trans hL
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (pow_nonneg hL' d) (norm_nonneg _))).mpr
  intro j
  rw [Real.norm_eq_abs,abs_mul,mul_comm _ ‖c‖,monomial,Finset.abs_prod]
  apply mul_le_mul ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm c j)) _
    (Finset.prod_nonneg fun _ _ => abs_nonneg _) (norm_nonneg _)
  have hb := Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => abs_nonneg (k (j.2 i)))
    (fun i _ => hk (j.2 i))
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hb
  exact hb.trans (pow_le_pow_right₀ hL (Nat.le_of_lt_succ j.1.isLt))

/-- Variable gains on a fixed finite family are absorbed in the
coefficient vector. The estimate remains uniform up to each fixed degree. -/
theorem Polynomial.rescale {hν : IsFreeBoundaryState betaChi ν}
    (h : Polynomial hν S a X Q R B) (hS : IsRawField S)
    (hl : HasFieldLimit atTop (fun i => law ν S (axialUnit hν) (a i)) (normalizedLaw Q))
    (hX : ∀ i, IsBoundedObservable (X i)) (hB : 0 ≤ B)
    (hf : ∀ i, HasCompactSupport ⇑(f i))
    (ho : ∀ i x, x ∈ tsupport ⇑(f i) → R < radius x)
    (l : Fin m → Fin 2) {k : ℕ → Fin m → ℝ} {L : ℝ}
    (hk : ∀ᶠ i in atTop, ∀ j, |k i j| ≤ L)
    {Y : ℕ → Ω → (Fin m → ℝ)}
    (hy : ∀ᶠ i in atTop, ∀ σ j, Y i σ j =
      k i j * field S (axialUnit hν) (a i) σ (componentTest (l j) (f j))) :
    MomentBound ν X Y B := by
  intro d ε hε
  let F (i : ℕ) := field S (axialUnit hν) (a i)
  let P (i : ℕ) (j : Index m d) := (term f l j).value ∘ F i
  have hc (j : Index m d) : (term f l j).compact := fun _ => hf _
  have hp (i) (j : Index m d) : IsBoundedObservable (P i j) :=
    .of_continuous (Origin.Point.Trim.sample_continuous hS (a i) (hc j))
  have hb (j : Index m d) : ∃ C, ∀ᶠ i in atTop, Cube.l2 ν.toMeasure (P i j) ≤ C :=
    norm_block hS hl (term f l j)
  have hv := uniform hX hp hb hB (fun c _ he =>
    h.lattice hS hl (⟨term f l,c⟩ : Table (Index m d)) hc (fun _ _ => ho _) he)
  let D := max 1 L
  let T := D^d
  have ht : 0 < T := pow_pos (zero_lt_one.trans_le (le_max_left _ _)) _
  filter_upwards [hv _ (div_pos hε ht),hk,hy] with i hi hi' hy' c
  let b := fun j => c j * monomial j (k i)
  have he (σ : Ω) : (∑ j, c j * monomial j (Y i σ)) = ∑ j, b j * P i j σ := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [monomial,hy',Finset.prod_mul_distrib,b,P,F,Function.comp_apply,term,Block.value,
      Block.tests,mul_assoc]
  have hd : ‖b‖ ≤ T * ‖c‖ :=
    cost c (le_max_left 1 L) (k i) (fun j => (hi' j).trans (le_max_right _ _))
  simp_rw [he]
  exact (hi b).trans (add_le_add_right ((mul_le_mul_of_nonneg_left hd
    (div_pos hε ht).le).trans_eq (by rw [← mul_assoc,div_mul_cancel₀ _ ht.ne'])) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Signal
end
