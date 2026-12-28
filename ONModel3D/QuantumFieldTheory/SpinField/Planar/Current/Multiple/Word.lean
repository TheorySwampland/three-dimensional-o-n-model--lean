module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Exterior.Ordered
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Pair

/-!
# Magnetic words over a finite index set

Positions carry an arbitrary finite index, so that a chosen group of
points can be moved into the unit ball without a listing order. The
exterior group has a radial norm with a polynomial cost in the spacing.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Stress Stress.Geometry Stress.Insertion Stress.Insertion.Radial
open Stress.Multiple.Expansion Stress.Multiple.Exterior
open Scaling NonGaussian MeasureTheory QFTInfra.Field.CorrelationFunction
open scoped RealInnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ q δ : ℝ} {m n : ℕ}
    {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The magnetic kernel at positions with a finite index. -/
def word (K : Kernel 2) (l : ι → Fin 2) (x : ι → Point 2) : ℝ :=
  K (Fintype.card ι) (l ∘ (Fintype.equivFin ι).symm) (x ∘ (Fintype.equivFin ι).symm)

/-- The kernel does not see the order of its arguments. -/
def Permutes (K : Kernel 2) : Prop :=
  ∀ m n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
    ∀ e : Fin m ≃ Fin n, K m (l ∘ e) (x ∘ e) = K n l x

theorem spin_magnetic (K : Kernel 2) (n : ℕ) (l : Fin n → Fin 2) :
    spin (magneticExtension K) n l = K n l := magneticExtension_spin K n l

theorem permutes_of_conformal (hc : (magneticExtension K).IsConformal (fun _ => Δ)) :
    Permutes K := by
  intro m n l x hx e
  have h := reindex hc l hx e
  rwa [spin_magnetic, spin_magnetic] at h

theorem word_eq (hp : Permutes K) {l : ι → Fin 2} {x : ι → Point 2}
    (hx : Function.Injective x) (e : Fin n ≃ ι) :
    word K l x = K n (l ∘ e) (x ∘ e) := by
  have h := hp n _ (l ∘ (Fintype.equivFin ι).symm) (x ∘ (Fintype.equivFin ι).symm)
    (hx.comp (Equiv.injective _)) (e.trans (Fintype.equivFin ι))
  refine h.symm.trans ?_
  exact congrArg₂ (fun (a : Fin n → Fin 2) (b : Config 2 n) => K n a b)
    (by funext i; simp) (by funext i; simp)

theorem word_congr (hp : Permutes K) {l : ι → Fin 2} {x : ι → Point 2}
    (hx : Function.Injective x) (e : κ ≃ ι) : word K (l ∘ e) (x ∘ e) = word K l x :=
  (word_eq hp hx ((Fintype.equivFin κ).symm.trans e)).symm

theorem word_dilate (hk : Conformal K Δ) (hq : 0 < q) (l : ι → Fin 2) {x : ι → Point 2}
    (hx : Function.Injective x) (o : Point 2) :
    word K l (fun i => q • (x i - o)) =
      q ^ (-(Fintype.card ι : ℝ) * Δ) * word K l x := by
  have h := (hk _ (l ∘ (Fintype.equivFin ι).symm) (x ∘ (Fintype.equivFin ι).symm)
    (hx.comp (Equiv.injective _))).1 1 (-(q • o)) q (by simp) hq
  rw [word, word, ← h]
  congr 1
  funext i
  simp [sub_eq_add_neg]

/-- The exterior group as a vector of the radial space. -/
def outer (K : Kernel 2) (Δ : ℝ) (l : κ → Fin 2) (y : κ → Point 2) :
    Space (magneticExtension K) Δ :=
  outerState (magneticExtension K) Δ (l ∘ (Fintype.equivFin κ).symm)
    (y ∘ (Fintype.equivFin κ).symm)

omit [Fintype ι] [Fintype κ] in
theorem elim_injective {x : ι → Point 2} {y : κ → Point 2} (hx : ∀ i, radius (x i) < 1)
    (hi : Function.Injective x) (hy : Function.Injective y) (hd : ∀ i, 1 < radius (y i)) :
    Function.Injective (Sum.elim x y) :=
  hi.sumElim hy fun i j he => ((hx i).trans (hd j)).ne (congrArg radius he)

theorem inner_outer (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (a : Fin m → Fin 2) {x : Config 2 m} (hx : Good x) (l : κ → Fin 2) {y : κ → Point 2}
    (hy : Function.Injective y) (hd : ∀ i, 1 < radius (y i)) :
    ⟪state (magneticExtension K) Δ a x, outer K Δ l y⟫ =
      word K (Sum.elim a l) (Sum.elim x y) := by
  let e : Fin (m + Fintype.card κ) ≃ Fin m ⊕ κ :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) (Fintype.equivFin κ).symm)
  have he {α : Type} (f : Fin m → α) (g : κ → α) :
      Sum.elim f g ∘ e = Fin.append f (g ∘ (Fintype.equivFin κ).symm) := by
    funext i
    cases i using Fin.addCases <;> simp [e]
  refine (outerState_pair hc a hx _ (hy.comp (Equiv.injective _)) (fun i => hd _)).trans ?_
  rw [spin_magnetic]
  refine Eq.trans ?_ (word_eq (permutes_of_conformal hc)
    (elim_injective hx.2.2 hx.1 hy hd) e).symm
  exact congrArg₂ (fun (b : Fin (m + Fintype.card κ) → Fin 2)
    (c : Config 2 (m + Fintype.card κ)) => K _ b c) (he a l).symm (he x y).symm

/-- Bring a chosen group into the unit ball about o and read it there. -/
theorem word_inner (hc : (magneticExtension K).IsConformal (fun _ => Δ)) (hk : Conformal K Δ)
    (hq : 0 < q) (o : Point 2) (a : Fin m → Fin 2) {x : Config 2 m} (l : κ → Fin 2)
    {y : κ → Point 2} (hx : Good fun i => q • (x i - o)) (hy : Function.Injective y)
    (hd : ∀ i, 1 < radius (q • (y i - o))) :
    word K (Sum.elim a l) (Sum.elim x y) = q ^ (((m : ℝ) + Fintype.card κ) * Δ) *
      ⟪state (magneticExtension K) Δ a (fun i => q • (x i - o)),
        outer K Δ l (fun i => q • (y i - o))⟫ := by
  have hs : Function.Injective fun p : Point 2 => q • (p - o) :=
    (smul_right_injective _ hq.ne').comp sub_left_injective
  have hy' : Function.Injective fun i => q • (y i - o) := hs.comp hy
  have hj : (fun i => q • (Sum.elim x y i - o)) =
      Sum.elim (fun i => q • (x i - o)) (fun i => q • (y i - o)) := by
    funext i
    cases i <;> rfl
  have hi : Function.Injective (Sum.elim x y) := by
    have h := elim_injective hx.2.2 hx.1 hy' hd
    rw [← hj] at h
    exact fun i j he => h (congrArg (fun p => q • (p - o)) he)
  rw [inner_outer hc a hx l hy' hd, ← hj, word_dilate hk hq _ hi o, ← mul_assoc,
    ← Real.rpow_add hq]
  have hz : ((m : ℝ) + Fintype.card κ) * Δ + -(Fintype.card (Fin m ⊕ κ) : ℝ) * Δ = 0 := by
    rw [Fintype.card_sum, Fintype.card_fin]
    push_cast
    ring
  rw [hz, Real.rpow_zero, one_mul]

/-- The exterior norm loses two inverse powers of the spacing per point. -/
theorem outer_norm (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hq : 0 < q) (o : Point 2)
    (l : κ → Fin 2) {y : κ → Point 2} (hδ : 0 < δ) (h₁ : δ ≤ 1)
    (hy : ∀ i j, i ≠ j → δ ≤ radius (y i - y j)) (ho : ∀ i, δ ≤ radius (y i - o))
    (hd : ∀ i, 2 ≤ q * radius (y i - o)) :
    q ^ ((Fintype.card κ : ℝ) * Δ) * ‖outer K Δ l (fun i => q • (y i - o))‖ ≤
      Wick.count (Fintype.card κ) *
        (((Fintype.card κ : ℝ) + 2) * (δ⁻¹) ^ 2) ^ Fintype.card κ := by
  have hc := magneticExtension_conformal hν hS h
  let e := (Fintype.equivFin κ).symm
  have hy' : ∀ i j, i ≠ j → δ ≤ radius ((y ∘ e) i - (y ∘ e) j) :=
    fun i j hij => hy _ _ fun he => hij (e.injective he)
  have hi : Function.Injective (y ∘ e) := by
    intro i j he
    by_contra hij
    have := hy' i j hij
    rw [he, sub_self] at this
    simp [radius] at this
    linarith
  have hm := measure_ordered hν hS h hq (x := o) (l ∘ e) hi fun i => hd (e i)
  have hw := ordered_le (Δ := Δ) (by linarith [h.lower]) (by linarith [h.upper]) hδ h₁
    (x := o) (y := y ∘ e) (fun i => ho _) hy'
  have he : ‖Stress.Multiple.Expansion.measure (magneticExtension K) Δ (l ∘ e) q o (y ∘ e)‖ =
      q ^ 3 * (q ^ ((Fintype.card κ : ℝ) * Δ) * ‖outer K Δ l (fun i => q • (y i - o))‖) := by
    rw [Stress.Multiple.Expansion.measure, innerSL_apply_norm, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg hq.le _), Real.rpow_add hq]
    have hp : q ^ (3 : ℝ) = q ^ 3 := Real.rpow_natCast q 3
    rw [hp, mul_comm (q ^ ((Fintype.card κ : ℝ) * Δ)), mul_assoc]
    rfl
  rw [he] at hm
  have hcount : 0 ≤ Wick.count (Fintype.card κ) := by unfold Wick.count; positivity
  exact (le_of_mul_le_mul_left hm (pow_pos hq 3)).trans
    (mul_le_mul_of_nonneg_left hw hcount)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple
end
