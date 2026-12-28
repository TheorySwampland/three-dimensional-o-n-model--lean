module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Join.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.RatioTest

/-! Transfer the two leg bounds to the analytic field readings at
separated points. Every mesh product uses the very same realization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Join

open Critical Critical.Interaction Collision Filter NonGaussian QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram
open NonGaussian.Bridge.Arm (readCharge)
open Length (Band)
open Heat.Sign (coefficient)
open scoped Topology

variable {S : LatticeFamily} {P : FieldLaw 2} {a z : ℕ → Spacing} {b : ℕ → Band}
  {n : ℕ} {Δ : ℝ} {X : Config 2 n} {x y : Point 2}

def insert (X : Config 2 n) (x y : Point 2) : Config 2 (n + 2) :=
  Fin.cons x (Fin.cons y X)

def reading (P : FieldLaw 2) (s : Fin n → Bool) (X : Config 2 n) : ℝ :=
  ∑ l : Fin n → Fin 2, coefficient s l * Equator.Magnetic.kernel P n l X

def error (P : FieldLaw 2) (Δ : ℝ) (s : Fin n → Bool)
    (X : Config 2 n) (x y : Point 2) : ℝ :=
  ∑ i ∈ negative s, reading P s (Function.update X i y) * powerKernel Δ x (X i)

theorem changed (hi : Function.Injective X) (hy : ∀ i, y ≠ X i) (i : Fin n) :
    Function.Injective (Function.update X i y) := by
  intro j k h
  by_cases hj : j = i
  · subst j
    by_contra hk
    rw [Function.update_self, Function.update_of_ne (Ne.symm hk)] at h
    exact hy k h
  by_cases hk : k = i
  · subst k
    rw [Function.update_self, Function.update_of_ne hj] at h
    exact (hy j h.symm).elim
  rw [Function.update_of_ne hj, Function.update_of_ne hk] at h
  exact hi h

theorem inserted (hi : Function.Injective X) (hx : ∀ i, x ≠ X i) (hy : ∀ i, y ≠ X i)
    (he : x ≠ y) : Function.Injective (insert X x y) := by
  refine Fin.cons_injective_of_injective ?_ (Fin.cons_injective_of_injective ?_ hi)
  · rintro ⟨i,hi'⟩
    cases i using Fin.cases with
    | zero => exact he hi'.symm
    | succ i => exact hx i (by simpa only [Fin.cons_succ] using hi'.symm)
  · exact fun ⟨i,hi'⟩ => hy i hi'.symm

private theorem enlarged_charge (A : Spacing) (s : Fin n → Bool)
    (X : Config 2 n) (x y : Point 2) :
    Heat.Sign.charge (Heat.Sign.append true s) (Collision.cell A ∘ insert X x y) =
      enlarged s (Collision.cell A ∘ X) (Collision.cell A x) (Collision.cell A y) := by
  have ht : Heat.Sign.tail (Collision.cell A ∘ insert X x y) = Collision.cell A ∘ X := by
    funext i
    simp only [Heat.Sign.tail,Function.comp_apply,insert,Fin.cons_succ]
  rw [Heat.Sign.charge_positive,ht,enlarged,mul_comm]
  rfl

private theorem cost_limit (h : Realization S b a z P) (hS : IsRawField S)
    (hs : Scales P Δ) (s : Fin n → Bool)
    (hi : Function.Injective X) (hx : ∀ i, x ≠ X i) (hy : ∀ i, y ≠ X i) :
    Tendsto (fun j => (z j).val ^ (n+2) * residue (b j) s (Collision.cell (a j) ∘ X)
      (Collision.cell (a j) x) (Collision.cell (a j) y)) atTop (𝓝 (error P Δ s X x y)) := by
  refine (tendsto_finsetSum (negative s) fun i _ =>
    (h.signed_limit hS s (changed hi hy i)).mul (pair_limit h hS hs (hx i))).congr fun j => ?_
  rw [residue,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [signed,Function.comp_update,latticePair,pow_add]
  exact mul_mul_mul_comm _ _ _ _

theorem sandwich (h : Realization S b a z P) (hS : IsRawField S)
    (hs : Scales P Δ) (s : Fin n → Bool) (hi : Function.Injective X)
    (hx : ∀ i, x ≠ X i) (hy : ∀ i, y ≠ X i) (he : x ≠ y) :
    reading P s X * powerKernel Δ x y - error P Δ s X y x ≤
      reading P (Heat.Sign.append true s) (insert X x y) ∧
    reading P (Heat.Sign.append true s) (insert X x y) ≤
      reading P s X * powerKernel Δ x y + error P Δ s X x y := by
  have hp := (h.signed_limit hS s hi).mul (pair_limit h hS hs he)
  have ht := h.signed_limit hS (Heat.Sign.append true s) (inserted hi hx hy he)
  constructor
  · refine le_of_tendsto_of_tendsto (hp.sub (cost_limit h hS hs s hi hy hx)) ht ?_
    filter_upwards with j
    rw [signed,signed,enlarged_charge, latticePair, mul_mul_mul_comm, ← pow_add, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (lower (Length.in_band (b j).property).1.le _ _ _ _)
      (pow_nonneg (z j).property.le _)
  · refine le_of_tendsto_of_tendsto ht (hp.add (cost_limit h hS hs s hi hx hy)) ?_
    filter_upwards with j
    rw [signed,signed,enlarged_charge, latticePair, mul_mul_mul_comm, ← pow_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (upper (Length.in_band (b j).property).1.le _ _ _ _)
      (pow_nonneg (z j).property.le _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Join
end
