module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Clamp.Inner.Form
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Transfer.Gram

/-! A weighted core form is stable under changes in its probability
amplitudes and under separate changes in its two readouts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Clamp.Inner

open Finset Matrix
open scoped Matrix.Norms.L2Operator

variable {X U Y Z : Type} [Fintype X] [Fintype U] [Fintype Y] [Fintype Z] [DecidableEq X]

private theorem sum_zuy (F : U → Y × Z → ℝ) :
    (∑ z, ∑ y, ∑ u, F u (y,z)) = ∑ w : U × (Y × Z), F w.1 w.2 := by
  rw [Fintype.sum_prod_type_right (fun w : U × (Y × Z) => F w.1 w.2),
    Fintype.sum_prod_type_right (fun s : Y × Z => ∑ u, F u s)]

omit [DecidableEq X] in
private theorem ring_total {p : Table X U Y Z} (ht : ∑ s, ∑ w, p w s = 1) :
    (∑ w : U × (Y × Z), ringColumn p w.1 w.2) = 1 := by
  rw [Fintype.sum_prod_type_right (fun w : U × (Y × Z) => ringColumn p w.1 w.2)]
  exact (sum_congr rfl fun s _ => (Fintype.sum_prod_type_right (fun w : X × U => p w s)).symm).trans ht

private theorem weighted_coefficient_compare {p q : Table X U Y Z} {m : Z → ℝ} (hm : ∀ z, 0 ≤ m z)
    {T : Matrix X X ℂ} (hT : ‖T‖ ≤ 1) {g h g' h' : Signal X U Y Z}
    (ρ e₁ e₂ : U → Y × Z → ℝ)
    (hρ : ∀ u s, ‖sliceVector p h u s‖ ≤ Real.sqrt (ρ u s) ∧
      ‖sliceVector q g' u s‖ ≤ Real.sqrt (ρ u s))
    (he : ∀ u s, ‖sliceVector p g u s - sliceVector q g' u s‖ ≤ Real.sqrt (e₁ u s) ∧
      ‖sliceVector p h u s - sliceVector q h' u s‖ ≤ Real.sqrt (e₂ u s))
    (ht : ∑ w : U × (Y × Z), ρ w.1 w.2 = 1) (hnρ : ∀ u s, 0 ≤ ρ u s)
    (hn₁ : ∀ u s, 0 ≤ e₁ u s) (hn₂ : ∀ u s, 0 ≤ e₂ u s) :
    (∑ z, m z * ‖coefficient m p T g h z - coefficient m q T g' h' z‖) ≤
      Real.sqrt (∑ w : U × (Y × Z), e₁ w.1 w.2) + Real.sqrt (∑ w : U × (Y × Z), e₂ w.1 w.2) := by
  have hz (z : Z) : m z * ‖coefficient m p T g h z - coefficient m q T g' h' z‖ ≤
      ‖jointCoefficient p T g h z - jointCoefficient q T g' h' z‖ := by
    by_cases hzero : m z = 0
    · simp only [hzero,zero_mul,norm_nonneg]
    rw [coefficient,coefficient,← sub_div,norm_div,Complex.norm_real,Real.norm_of_nonneg (hm z),mul_div_cancel₀ _ hzero]
  have hs (z : Z) : ‖jointCoefficient p T g h z - jointCoefficient q T g' h' z‖ ≤
      ∑ y, ∑ u, (Real.sqrt (e₁ u (y,z)) * Real.sqrt (ρ u (y,z)) + Real.sqrt (e₂ u (y,z)) * Real.sqrt (ρ u (y,z))) := by
    simp only [jointCoefficient,← sum_sub_distrib]
    refine (norm_sum_le _ _).trans (sum_le_sum fun y _ => (norm_sum_le _ _).trans (sum_le_sum fun u _ => ?_))
    have hl := hρ u (y,z)
    have hd := he u (y,z)
    refine (norm_form_sub_le hT _ _ _ _).trans (add_le_add ?_ ?_)
    · exact mul_le_mul hd.1 hl.1 (norm_nonneg _) (Real.sqrt_nonneg _)
    · rw [mul_comm (Real.sqrt (e₂ u (y,z)))]
      exact mul_le_mul hl.2 hd.2 (norm_nonneg _) (Real.sqrt_nonneg _)
  have hCS (F : U → Y × Z → ℝ) (hn : ∀ u s, 0 ≤ F u s) :
      (∑ w : U × (Y × Z), Real.sqrt (F w.1 w.2) * Real.sqrt (ρ w.1 w.2)) ≤
        Real.sqrt (∑ w : U × (Y × Z), F w.1 w.2) := by
    refine (Real.sum_mul_le_sqrt_mul_sqrt univ
      (fun w : U × (Y × Z) => Real.sqrt (F w.1 w.2))
      (fun w : U × (Y × Z) => Real.sqrt (ρ w.1 w.2))).trans ?_
    simp only [Real.sq_sqrt (hn _ _),Real.sq_sqrt (hnρ _ _),ht,Real.sqrt_one,mul_one,le_refl]
  calc
    _ ≤ ∑ z, ∑ y, ∑ u, (Real.sqrt (e₁ u (y,z)) * Real.sqrt (ρ u (y,z)) +
          Real.sqrt (e₂ u (y,z)) * Real.sqrt (ρ u (y,z))) := sum_le_sum fun z _ => (hz z).trans (hs z)
    _ ≤ _ := by
      rw [sum_zuy (fun u s => Real.sqrt (e₁ u s) * Real.sqrt (ρ u s) +
        Real.sqrt (e₂ u s) * Real.sqrt (ρ u s))]
      rw [sum_add_distrib]
      exact add_le_add (hCS e₁ hn₁) (hCS e₂ hn₂)

omit [Fintype U] [Fintype Y] [Fintype Z] [DecidableEq X] in
private theorem norm_sliceVector_redraw_le (p q : Table X U Y Z) {g : Signal X U Y Z}
    (hg : ∀ w s, ‖g w s‖ ≤ 1) (u : U) (s : Y × Z) :
    ‖sliceVector p g u s - sliceVector q g u s‖ ≤
      Real.sqrt (∑ x, (Real.sqrt (p (x,u) s) - Real.sqrt (q (x,u) s)) ^ 2) := by
  rw [← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),
    Real.sq_sqrt (sum_nonneg fun x _ => sq_nonneg _),EuclideanSpace.norm_sq_eq]
  refine sum_le_sum fun x _ => ?_
  change ‖g (x,u) s * (Real.sqrt (p (x,u) s) : ℂ) -
    g (x,u) s * (Real.sqrt (q (x,u) s) : ℂ)‖ ^ 2 ≤ _
  rw [← mul_sub,← Complex.ofReal_sub,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  exact mul_le_of_le_one_left (sq_nonneg _) (by simpa using pow_le_pow_left₀ (norm_nonneg _) (hg _ _) 2)

theorem coefficient_error {p : Table X U Y Z} (hp : ∀ w s, 0 ≤ p w s) (ht : ∑ s, ∑ w, p w s = 1)
    {I : Type} [Fintype I] [DecidableEq I] [DecidableEq U] (a : X × U → I) {r : ℝ} (hr : 0 < r)
    {T : Matrix X X ℂ} (hT : ‖T‖ ≤ 1) {g h : Signal X U Y Z}
    (hg : ∀ w s, ‖g w s‖ ≤ 1) (hh : ∀ w s, ‖h w s‖ ≤ 1) :
    (∑ z, massZ p z * ‖coefficient (massZ p) p T g h z -
      coefficient (massZ p) (regularized p a r) T g h z‖) ≤
      2 * Real.sqrt (tvLeft p a + r * Fintype.card I) := by
  let q := regularized p a r
  let E (u : U) (s : Y × Z) := ∑ x, (Real.sqrt (p (x,u) s) - Real.sqrt (q (x,u) s)) ^ 2
  have hq := regularized_nonneg hp a hr
  have hn (u : U) (s : Y × Z) : 0 ≤ E u s := sum_nonneg fun _ _ => sq_nonneg _
  have hM (z : Z) : 0 ≤ massZ p z := sum_nonneg fun y _ => sum_nonneg fun w _ => hp w (y,z)
  have hρ (u : U) (s : Y × Z) : 0 ≤ ringColumn p u s := sum_nonneg fun x _ => hp (x,u) s
  have hρ' (u : U) (s : Y × Z) : ‖sliceVector p h u s‖ ≤ Real.sqrt (ringColumn p u s) ∧
      ‖sliceVector q g u s‖ ≤ Real.sqrt (ringColumn p u s) :=
    ⟨norm_sliceVector_le hp hh u s,(norm_sliceVector_le hq hg u s).trans
      (Real.sqrt_le_sqrt (regularized_ring_le hp a hr u s))⟩
  have hE : (∑ w : U × (Y × Z), E w.1 w.2) ≤ tvLeft p a + r * Fintype.card I := by
    refine le_trans ?_ (regularized_l1 hp ht a hr)
    rw [Fintype.sum_prod_type_right]
    refine sum_le_sum fun s _ => ?_
    rw [Fintype.sum_prod_type_right (fun w : X × U => |p w s - q w s|)]
    exact sum_le_sum fun u _ => sum_le_sum fun x _ => Channel.sqrt_sub_sq (hp _ _) (hq _ _)
  refine (weighted_coefficient_compare hM hT (ringColumn p) E E hρ'
    (fun u s => ⟨norm_sliceVector_redraw_le p q hg u s,norm_sliceVector_redraw_le p q hh u s⟩)
    (ring_total ht) hρ hn hn).trans ?_
  rw [← two_mul]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hE) zero_le_two

omit [Fintype U] [Fintype Y] [Fintype Z] [DecidableEq X] in
private theorem norm_sliceVector_change {p : Table X U Y Z} (hp : ∀ w s, 0 ≤ p w s)
    (g g' : Signal X U Y Z) (u : U) (s : Y × Z) :
    ‖sliceVector p g u s - sliceVector p g' u s‖ ≤
      Real.sqrt (∑ x, p (x,u) s * ‖g (x,u) s - g' (x,u) s‖ ^ 2) := by
  rw [← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),
    Real.sq_sqrt (sum_nonneg fun x _ => mul_nonneg (hp (x,u) s) (sq_nonneg _)),EuclideanSpace.norm_sq_eq]
  refine sum_le_sum fun x _ => ?_
  change ‖g (x,u) s * (Real.sqrt (p (x,u) s) : ℂ) -
    g' (x,u) s * (Real.sqrt (p (x,u) s) : ℂ)‖ ^ 2 ≤ _
  rw [← sub_mul,norm_mul,mul_pow,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (hp _ _),mul_comm]

theorem coefficient_readout_error {p : Table X U Y Z} (hp : ∀ w s, 0 ≤ p w s)
    (ht : ∑ s, ∑ w, p w s = 1) {T : Matrix X X ℂ} (hT : ‖T‖ ≤ 1)
    {g h g' h' : Signal X U Y Z} (hg' : ∀ w s, ‖g' w s‖ ≤ 1) (hh : ∀ w s, ‖h w s‖ ≤ 1) :
    (∑ z, massZ p z * ‖coefficient (massZ p) p T g h z - coefficient (massZ p) p T g' h' z‖) ≤
      Real.sqrt (∑ s, ∑ w, p w s * ‖g w s - g' w s‖ ^ 2) +
      Real.sqrt (∑ s, ∑ w, p w s * ‖h w s - h' w s‖ ^ 2) := by
  let E (a b : Signal X U Y Z) (u : U) (s : Y × Z) := ∑ x, p (x,u) s * ‖a (x,u) s - b (x,u) s‖ ^ 2
  have hE (a b : Signal X U Y Z) : (∑ w : U × (Y × Z), E a b w.1 w.2) =
      ∑ s, ∑ w, p w s * ‖a w s - b w s‖ ^ 2 := by
    rw [Fintype.sum_prod_type_right]
    exact sum_congr rfl fun s _ => (Fintype.sum_prod_type_right (fun w : X × U => p w s * ‖a w s - b w s‖ ^ 2)).symm
  simp only [← hE]
  refine weighted_coefficient_compare (fun z => sum_nonneg fun y _ => sum_nonneg fun w _ => hp w (y,z))
    hT (ringColumn p) (E g g') (E h h')
    (fun u s => ⟨norm_sliceVector_le hp hh u s,norm_sliceVector_le hp hg' u s⟩)
    (fun u s => ⟨norm_sliceVector_change hp g g' u s,norm_sliceVector_change hp h h' u s⟩)
    (ring_total ht) (fun u s => sum_nonneg fun x _ => hp (x,u) s)
    (fun u s => sum_nonneg fun x _ => mul_nonneg (hp (x,u) s) (sq_nonneg _))
    (fun u s => sum_nonneg fun x _ => mul_nonneg (hp (x,u) s) (sq_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Clamp.Inner
end
