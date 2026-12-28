module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Prediction.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Linear

/-! Replacing separated thermal slots one at a time. A bounded
approximation is only needed in the free prediction norm. Its pointwise
bound is paid in the final term multiplying the vanishing source mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Prediction

open MeasureTheory StatisticalMechanics.PhaseDiagram
open Stress.Fixed (IsBoundedObservable)
open NonGaussian (betaChi)

structure Change (F G : Probe) (r : ℕ) (M η D : ℝ) : Prop where
  before : Local F r M
  after : Local G r M
  error : Local (F - G) r η
  bound : ∀ σ, |G σ| ≤ D

variable {I : Type} [Fintype I] {X : Probe} {s : ℕ} {z : I → Site} {r : I → ℕ}
  {F G : I → Probe} {C M η D : ℝ}

private theorem mixed_integrable (z : I → Site) (hx : IsBoundedObservable X)
    (hf : ∀ i, IsBoundedObservable (F i)) :
    Integrable (fun σ => X σ *
      ∏ i, F i (QFTInfra.Lattice.MaximalCorrelation.translate (z i) σ)) vacuum :=
  (hx.mul (IsBoundedObservable.prod _ (fun i => (hf i).translate (z i)))).integrable
    (XY.freeState betaChi)

variable [DecidableEq I]

private def pick (F G : I → Probe) (S : Finset I) (i : I) : Probe :=
  if i ∈ S then F i else G i

omit [Fintype I] in
private theorem local_pick (h : ∀ i, Change (F i) (G i) (r i) M η D) (S : Finset I) (i : I) :
    Local (pick F G S i) (r i) M := by
  unfold pick
  split
  · exact (h i).before
  · exact (h i).after

private theorem difference (hx : Local X s M)
    (h : ∀ i, Change (F i) (G i) (r i) M η D) (z : I → Site) {S : Finset I} {j : I}
    (hj : j ∉ S) :
    mixed X z (pick F G (insert j S)) - mixed X z (pick F G S) =
      mixed X z (Function.update (pick F G S) j (F j - G j)) := by
  have hi (T : Finset I) := mixed_integrable z hx.bounded
    (fun i => (local_pick h T i).bounded)
  rw [mixed, mixed, mixed, ← integral_sub (hi _) (hi _)]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  let u (i : I) := QFTInfra.Lattice.MaximalCorrelation.translate (z i) σ
  let P (Y : I → Probe) := ∏ i ∈ Finset.univ.erase j, Y i (u i)
  have h₁ : P (pick F G (insert j S)) = P (pick F G S) :=
    Finset.prod_congr rfl fun i hi' => by simp [pick, Finset.ne_of_mem_erase hi']
  have h₂ : P (Function.update (pick F G S) j (F j - G j)) = P (pick F G S) :=
    Finset.prod_congr rfl fun i hi' => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi')]
  simp_rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  dsimp only [P, u] at h₁ h₂
  rw [h₁, h₂, Function.update_self]
  simp only [pick, Finset.mem_insert_self, ite_true, ite_eq_right hj, Pi.sub_apply]
  ring

/-- Uniform cost per replacement at fixed order. -/
def price (C M : ℝ) (k : ℕ) := C * M * (C * (C * M) ^ (k - 1))

private theorem step (hc : Pin C) (hC : 0 < C) (hcube : Cubes s z r) (hx : Local X s M)
    (h : ∀ i, Change (F i) (G i) (r i) M η D) {S : Finset I} {j : I} (hj : j ∉ S) :
    |mixed X z (pick F G (insert j S)) - mixed X z (pick F G S)| ≤
      price C M (Fintype.card I) * η := by
  let Y : I → ℝ := fun i => if i = j then η else M
  have hl (i : I) : Local (Function.update (pick F G S) j (F j - G j) i) (r i) (Y i) := by
    by_cases he : i = j
    · subst i
      simpa [Y] using (h j).error
    · rw [Function.update_of_ne he, show Y i = M from ite_eq_right he]
      exact local_pick h S i
  rw [difference hx h z hj]
  refine (hcube.product hC hc hx hl).trans_eq ?_
  have he : (∏ i ∈ Finset.univ.erase j, C * Y i) =
      (C * M) ^ (Fintype.card I - 1) := by
    have hu : (∏ i ∈ Finset.univ.erase j, C * Y i) =
        ∏ _i ∈ Finset.univ.erase j, C * M :=
      Finset.prod_congr rfl fun _ hi => by simp [Y, Finset.ne_of_mem_erase hi]
    rw [hu, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), he, show Y j = η from ite_eq_left rfl]
  unfold price
  ring

omit [DecidableEq I] in
private theorem truncation (hx : Local X s M) (hn : ∀ σ, 0 ≤ X σ)
    (hz : I → Site) (h : ∀ i, Change (F i) (G i) (r i) M η D) :
    |mixed X hz G| ≤ (∫ σ, X σ ∂vacuum) * D ^ Fintype.card I := by
  rw [mixed, ← integral_mul_const]
  have hi := mixed_integrable hz hx.bounded fun i => (h i).after.bounded
  refine abs_integral_le_integral_abs.trans (integral_mono hi.abs
    ((hx.bounded.integrable (XY.freeState betaChi)).mul_const _) fun σ => ?_)
  rw [abs_mul, abs_of_nonneg (hn σ), Finset.abs_prod, ← Finset.card_univ,
    ← Finset.prod_const]
  exact mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => (h i).bound _)) (hn σ)

omit [DecidableEq I] in
theorem replace (hc : Pin C) (hC : 0 < C) (hcube : Cubes s z r) (hx : Local X s M)
    (hn : ∀ σ, 0 ≤ X σ) (h : ∀ i, Change (F i) (G i) (r i) M η D) :
    |mixed X z F| ≤ (∫ σ, X σ ∂vacuum) * D ^ Fintype.card I +
      Fintype.card I * price C M (Fintype.card I) * η := by
  classical
  have hp (S : Finset I) : |mixed X z (pick F G S)| ≤
      (∫ σ, X σ ∂vacuum) * D ^ Fintype.card I +
        S.card * price C M (Fintype.card I) * η := by
    induction S using Finset.induction_on with
    | empty =>
      simpa [show pick F G ∅ = G by funext i; simp [pick]] using truncation hx hn z h
    | @insert j S hj ih =>
      have hd := step hc hC hcube hx h hj
      have hi := abs_add_le (mixed X z (pick F G (insert j S)) - mixed X z (pick F G S))
        (mixed X z (pick F G S))
      rw [sub_add_cancel] at hi
      rw [Finset.card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one]
      linarith only [hd, ih, hi]
  simpa [show pick F G Finset.univ = F by funext i; simp [pick]] using hp Finset.univ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Prediction
