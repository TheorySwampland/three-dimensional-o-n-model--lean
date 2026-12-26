module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Correction.Log
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Low.Slot
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Endpoint

/-! Marked bounds on all kept cumulant differences through third order. The
one-slot shift uses the ordinary posterior and does not depend on the chosen density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Correction

open Finset MeasureTheory Table.Partition Report Deficit.Subspace

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
    {V Ω : Type} {D : Finset Site} {R r : ℕ} {s w A C L u : ℝ} {p t : ℤ}
    {E H : (Ω → ℝ) → ℝ} {Q : Site → Ω → ℝ} {J : Type} [Fintype J] [DecidableEq J]
    {X : J → Finset Site}

/-- The marked estimate for Appell means in one kept state. -/
def Appell (D : Finset Site) (R : ℕ) (E H : (Ω → ℝ) → ℝ) (Q : Site → Ω → ℝ)
    (C : ℝ) : Prop :=
  ∀ (J : Type) [Fintype J] [DecidableEq J], Fintype.card J ≤ 3 → ∀ X : J → Finset Site,
    (∀ a, X a ⊆ D) → ∀ (t : ℤ) (u : ℝ), 1/R ≤ u → u ≤ 1 →
      ∀ a : J, (∀ x ∈ X a, x 0 ∈ levels t u R) →
        rect X (fun x => H (Tensor.appell E Q x)) ≤ C * u^(1/8:ℝ)

/-- Recover the kept cumulants from the Appell estimates by taking a logarithm. -/
theorem Appell.relative_bound (h : Appell (ahead (slab s w R) A R r p) R E H Q C)
    (hH : LinearOn H Q) (hone : H (fun _ => 1) = 1) (hC : 1 ≤ C)
    (h₃ : Fintype.card J ≤ 3) (hx : ∀ a, X a ⊆ ahead (slab s w R) A R r p)
    (hu : 1/R ≤ u) (hu' : u ≤ 1) (a : J) (hi : ∀ x ∈ X a, x 0 ∈ levels t u R) :
    rect X (fun x => Tensor.joint H Q x - Tensor.joint E Q x) ≤
      162 * C^3 * u^(1/8:ℝ) := by
  have h₀ := (by positivity : (0:ℝ) ≤ 1/R).trans hu
  have : Nonempty J := ⟨a⟩
  let K : Family J Site := fun _ y => H (Tensor.appell E Q y)
  let w₀ := Terminal.marked a (u^(1/8:ℝ)) (fun _ => C)
  have hw : ∀ i, 0 ≤ w₀ i := marked_nonneg (by positivity) (fun _ => by linarith) _
  have hd (B : Finset J) (hb : B.Nonempty) : amount X K B ≤ ∏ i ∈ B, w₀ i := by
    have h₃' : Fintype.card ↥B ≤ 3 := by simpa using (card_le_univ B).trans h₃
    have hB := le_self_pow₀ hC (card_pos.mpr hb).ne'
    rw [show ∏ i ∈ B, w₀ i = _ from marked_const C]
    by_cases ha : a ∈ B
    · rw [ite_eq_left ha]
      exact (h _ h₃' (fun b : ↥B => X b.val) (fun b => hx _) _ _ hu hu' ⟨a,ha⟩ hi).trans
        (mul_le_mul_of_nonneg_right hB (by positivity))
    · rw [ite_eq_right ha,mul_one]
      obtain ⟨j,hj⟩ := hb
      have h₂ := h _ h₃' (fun b : ↥B => X b.val) (fun b => hx _) 0 1 (hu.trans hu')
        le_rfl ⟨j,hj⟩ (fun _ hy => all_levels (mem_filter.mp (hx j hy)).1)
      rw [Real.one_rpow,mul_one] at h₂
      exact h₂.trans hB
  simp_rw [relative (E := E) hH hone]
  refine (rect_loga h₃ hw hd).trans ?_
  unfold w₀
  rw [marked_full,prod_const,card_univ,← mul_assoc]
  gcongr

theorem signal_single (h : Setting β ν i j) (hJ : Fintype.card J = 1)
    (x : J → Site) (a : J) :
    Tensor.appell (state ν.toMeasure) (signalAt i j ν R) x = signalAt i j ν R (x a) := by
  have h₁ : (univ : Finset J) = {a} :=
    eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_univ _))
      (by rw [card_univ,hJ,card_singleton]) |>.symm
  funext σ
  rw [Tensor.appell,corrected_eq,h₁]
  exact Mirror.wick_single (Growth.reflected h.state).2.1 x a σ

theorem shift_bound (h : Setting β ν i j)
    {E : (SpinConfiguration N → ℝ) → ℝ}
    (hL : LowBound i j ν R D E C) (hC : 0 ≤ C)
    (hx : ∀ a, X a ⊆ D) (hu : 1/R ≤ u) (hu' : u ≤ 1)
    (a : J) (hi : ∀ x ∈ X a, x 0 ∈ levels t u R) (hR : 1 ≤ R) :
    rect X (fun x => if Fintype.card J = 1 then ∏ b, E (signalAt i j ν R (x b)) else 0) ≤
      C * u^(1/8:ℝ) := by
  have h₀ := (by positivity : (0:ℝ) < 1/R).trans_le hu
  by_cases hj : Fintype.card J = 1
  swap
  · simp only [hj,ite_false,rect,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,sum_const_zero,Real.sqrt_zero]
    positivity
  have h₁ : (univ : Finset J) = {a} :=
    eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_univ _))
      (by rw [card_univ,hj,card_singleton]) |>.symm
  have h₂ := hL J (by omega) X hx t u hu hu' a hi
  simp_rw [signal_single h hj _ a] at h₂
  simp only [ite_eq_left hj,h₁,prod_singleton]
  exact h₂.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge h₀ hu' (by norm_num)) hC)


/-- Low orders on arbitrary rectangles. The first estimate also includes the
shift of the linear term, while the second one is a difference of cumulants. -/
def Bands (D : Finset Site) (R : ℕ) (E₀ E H : (Ω → ℝ) → ℝ) (Q : Site → Ω → ℝ)
    (C : ℝ) : Prop :=
  ∀ (J : Type) [Fintype J] [DecidableEq J], Fintype.card J ≤ 3 → ∀ X : J → Finset Site,
    (∀ a, X a ⊆ D) → ∀ (t : ℤ) (u : ℝ), 1/R ≤ u → u ≤ 1 →
      ∀ a : J, (∀ x ∈ X a, x 0 ∈ levels t u R) →
        rect X (delta E₀ H Q (fun y => E (Q y))) ≤ C * u^(1/8:ℝ) ∧
        rect X (fun x => Tensor.joint H Q x - Tensor.joint E₀ Q x) ≤ C * u^(1/8:ℝ)

theorem bands (h : Setting β ν i j)
    {E H : (SpinConfiguration N → ℝ) → ℝ}
    (hh : Region s w A R r p)
    (hL : LowBound i j ν R (ahead (slab s w R) A R r p) E C)
    (hA : Appell (ahead (slab s w R) A R r p) R (state ν.toMeasure) H (signalAt i j ν R)
      ((r:ℝ)^L)) (hH : LinearOn H (signalAt i j ν R)) (hone : H (fun _ => 1) = 1)
    (hC : 0 ≤ C) (hC' : C ≤ (r:ℝ)^L) (hL' : 0 ≤ L) :
    Bands (ahead (slab s w R) A R r p) R (state ν.toMeasure) E H (signalAt i j ν R)
      ((r:ℝ)^(3*L+1)) := by
  intro J _ _ h₃ X hx t u hu hu' a hi
  have hR := (by norm_num : 1 ≤ 16).trans hh.radius
  have hu₀ := (by positivity : (0:ℝ) ≤ 1/R).trans hu
  have hr' : (216:ℝ) ≤ r := by exact_mod_cast hh.large
  have hr₀ := zero_lt_one.trans_le hh.order'
  have h₁ := Real.one_le_rpow hh.order' hL'
  have hz := hA.relative_bound hH hone h₁ h₃ hx hu hu' a hi
  have hs := shift_bound h hL hC hx hu hu' a hi hR
  have hc : 162 * ((r:ℝ)^L)^3 + C ≤ (r:ℝ)^(3*L+1) := by
    have h₂ := hC'.trans (le_self_pow₀ h₁ (by decide : (3:ℕ) ≠ 0))
    rw [Real.rpow_add_one hr₀.ne',mul_comm 3,show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_mul_natCast hr₀.le]
    nlinarith [mul_le_mul_of_nonneg_right hr' (pow_nonneg (zero_le_one.trans h₁) 3)]
  constructor
  · have he : delta (J := J) (state ν.toMeasure) H (signalAt i j ν R)
        (fun y => E (signalAt i j ν R y)) =
      fun x => (Tensor.joint H (signalAt i j ν R) x - baseJet i j ν R x) -
        (if Fintype.card J = 1 then ∏ b, E (signalAt i j ν R (x b)) else 0) := by
      funext x; rw [delta,← sub_sub]
    rw [he]
    refine (rect_sub _ _ _).trans ((add_le_add hz hs).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  · exact hz.trans (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right hC).trans hc)
      (by positivity))


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Correction
end
