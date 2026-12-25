module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Colour.Cloud
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Colour.Toll
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Result

/-! All moments of a window of labels of one plane are bounded, uniformly in the window. The
labels may read one site, and every label costs the loss of its distance to the nearest other
one, whose square is summable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open Decay.Far (loss loss_nonneg one_le_loss loss_square_sum)
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius radius_sub radius_le)
open QuantumFieldTheory.SpinField.Critical.Charge (coord continuous_coord)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The loss of two sites. -/
def siteLoss (T : ℕ) (x y : Site) : ℝ := loss T (max 1 (radius (x - y)))

theorem siteLoss_near (T : ℕ) (x y z : Site) (h : siteLoss T x y ≤ siteLoss T y z) :
    siteLoss T x y ≤ 2 ^ (5/4 : ℝ) * siteLoss T x z := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp [siteLoss,loss]
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  have p1 (u v : Site) : (0:ℝ) < ((max 1 (radius (u - v)) : ℕ) : ℝ) := by
    exact_mod_cast (le_max_left 1 _ : 1 ≤ max 1 (radius (u - v)))
  have h1 : (max 1 (radius (y - z)) : ℕ) ≤ max 1 (radius (x - y)) := by
    by_contra! h2
    have h3 : siteLoss T y z < siteLoss T x y := by
      unfold siteLoss loss
      refine Real.rpow_lt_rpow (by positivity) ?_ (by norm_num)
      exact div_lt_div_of_pos_left (by positivity) (p1 x y) (by exact_mod_cast h2)
    exact absurd h (not_le.mpr h3)
  have h2 : (max 1 (radius (x - z)) : ℕ) ≤ 2 * max 1 (radius (x - y)) := by
    have h3 := Growth.radius_add (x - y) (y - z)
    rw [sub_add_sub_cancel] at h3
    have h4 := le_max_right 1 (radius (y - z))
    have h5 := le_max_right 1 (radius (x - y))
    have h6 := le_max_left 1 (radius (x - y))
    refine max_le (by omega) (by omega)
  unfold siteLoss loss
  rw [← Real.mul_rpow (by norm_num) (by positivity)]
  refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
  rw [← mul_div_assoc,div_le_div_iff₀ (p1 x y) (p1 x z)]
  have h3 : ((max 1 (radius (x - z)) : ℕ) : ℝ) ≤ 2 * ((max 1 (radius (x - y)) : ℕ) : ℝ) := by
    exact_mod_cast h2
  nlinarith

/-- The distance of one point of a cloud to the nearest other one. -/
def nearest {n : ℕ} (T : ℕ) (x : Fin n → Site) (k : Fin n) : ℕ :=
  Finset.univ.inf' ⟨k,Finset.mem_univ k⟩ fun l => if l = k then 4 * T else max 1 (radius (x k - x l))

theorem nearest_spec {n : ℕ} {T : ℕ} (hT : 1 ≤ T) (x : Fin n → Site) (k : Fin n) :
    1 ≤ nearest T x k ∧ nearest T x k ≤ 4 * T ∧
      (∀ l, k ≠ l → nearest T x k ≤ max 1 (radius (x k - x l))) ∧
        loss T (nearest T x k) ≤ throng (siteLoss T) x k := by
  obtain ⟨l,-,hl⟩ := Finset.exists_mem_eq_inf' ⟨k,Finset.mem_univ k⟩ fun l =>
    if l = k then 4 * T else max 1 (radius (x k - x l))
  refine ⟨?_,(Finset.inf'_le _ (Finset.mem_univ k)).trans (by simp),fun l hkl =>
    (Finset.inf'_le _ (Finset.mem_univ l)).trans (by simp [hkl.symm]),?_⟩
  · refine Finset.le_inf' _ _ fun l _ => ?_
    split_ifs
    · omega
    · exact le_max_left _ _
  · unfold nearest
    rw [hl]
    by_cases hlk : l = k
    · simp only [hlk,ite_true]
      refine le_trans (le_of_eq ?_) (one_le_throng _ x k)
      have : (0:ℝ) < T := by exact_mod_cast hT
      rw [loss]
      push_cast
      rw [div_self (by positivity),Real.one_rpow]
    · simp only [hlk,ite_false]
      exact le_throng (siteLoss T) x hlk

/-- The sum of the losses of a cloud in a box. -/
theorem cloud_sum (L n : ℕ) (hL : 1 ≤ L) : ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, 1 ≤ R →
    ∑ x ∈ Fintype.piFinset (fun _ : Fin n => box (L * R)), (1 / (R:ℝ) ^ 3) ^ n *
      ∏ k, throng (siteLoss (L * R)) x k ≤ C := by
  obtain ⟨C,hC,h1⟩ := loss_square_sum
  let A : ℝ := max 1 ((27 + C) * L ^ 3)
  have hA : 1 ≤ A := le_max_left _ _
  refine ⟨|cloud (2 ^ (5/4 : ℝ)) A n| + 1,by positivity,fun R hR => ?_⟩
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  have hT : 1 ≤ L * R := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h2 := throng_sum (φ := siteLoss (L * R)) (X := box (L * R)) (w := 1 / (R:ℝ) ^ 3) (A := A)
    (Real.one_le_rpow one_le_two (by norm_num)) (siteLoss_near (L * R)) (by positivity) hA (by
      refine le_trans ?_ (le_max_right _ _)
      rw [mul_one_div,div_le_iff₀ (by positivity)]
      refine (Tensor.card_box_le hL hR).trans ?_
      have : 0 ≤ C * (L:ℝ) ^ 3 * (R:ℝ) ^ 3 := by positivity
      nlinarith) (fun y hy => by
      refine le_trans ?_ (le_max_right _ _)
      rw [← Finset.mul_sum,one_div,inv_mul_le_iff₀ (by positivity)]
      have h3 : ∑ z ∈ box (L * R), siteLoss (L * R) z y ^ 2 ≤
          ∑ u ∈ box (2 * (L * R)), loss (L * R) (max 1 (radius u)) ^ 2 := by
        let e : Site ↪ Site := (Equiv.subRight y).toEmbedding
        have e1 : ∑ z ∈ box (L * R), siteLoss (L * R) z y ^ 2 =
            ∑ u ∈ (box (L * R)).map e, loss (L * R) (max 1 (radius u)) ^ 2 := by
          rw [Finset.sum_map]
          rfl
        rw [e1]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) fun u _ _ => sq_nonneg _
        obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hu
        refine radius_le.mp ?_
        change radius (z - y) ≤ _
        have h4 := Growth.radius_add z (-y)
        rw [Growth.radius_neg,← sub_eq_add_neg] at h4
        have h5 := radius_le.mpr hz
        have h6 := radius_le.mpr hy
        omega
      refine h3.trans ((h1 _ hT).trans ?_)
      push_cast
      have : 0 ≤ (L:ℝ) ^ 3 * (R:ℝ) ^ 3 := by positivity
      nlinarith) n Finset.univ
  exact h2.trans ((le_abs_self _).trans (by linarith))

/-- A window of labels of the plane, double ones if `b`. -/
def planar (i j : Fin N) (b : Bool) (w : Site →₀ ℝ) (σ : SpinConfiguration N) : ℂ :=
  w.sum fun x r => (r : ℂ) * if b then coord i j (σ x) ^ 2 else coord i j (σ x)

theorem continuous_mark_value (m : Mark) : Continuous fun σ : SpinConfiguration N => m.value i j σ := by
  have hc : Continuous fun σ : SpinConfiguration N => coord i j (σ m.site) :=
    (continuous_coord i j).comp (continuous_apply m.site)
  refine (continuous_signed m.sign).comp ?_
  split_ifs
  · exact hc.pow 2
  · exact hc

/-- The even moments as sums over the sites. -/
theorem planar_power (b : Bool) (w : Site →₀ ℝ) (m : ℕ) {X : Finset Site} (hX : w.support ⊆ X)
    (σ : SpinConfiguration N) : ((‖planar i j b w σ‖ ^ (2 * m) : ℝ) : ℂ) =
      ∑ x ∈ Fintype.piFinset (fun _ : Fin (m + m) => X), ((∏ k, w (x k) : ℝ) : ℂ) *
        ∏ k, (Mark.mk b (Fin.addCases (motive := fun _ => Bool) (fun _ => true) (fun _ => false) k)
          (x k)).value i j σ := by
  let s : Fin (m + m) → Bool := Fin.addCases (motive := fun _ => Bool) (fun _ => true) fun _ => false
  have h1 (k : Fin (m + m)) : signed (s k) (planar i j b w σ) =
      ∑ x ∈ X, (w x : ℂ) * (Mark.mk b (s k) x).value i j σ := by
    have h2 : planar i j b w σ = ∑ x ∈ X, (w x : ℂ) * if b then coord i j (σ x) ^ 2 else coord i j (σ x) :=
      Finsupp.sum_of_support_subset _ hX _ fun _ _ => by simp
    have h4 (t : Bool) (z : Site → ℂ) : signed t (∑ x ∈ X, (w x : ℂ) * z x) =
        ∑ x ∈ X, (w x : ℂ) * signed t (z x) := by
      cases t
      · simp only [signed,Bool.false_eq_true,ite_false,map_sum,map_mul,Complex.conj_ofReal]
      · rfl
    rw [h2,h4]
    rfl
  have h3 : ∏ k, signed (s k) (planar i j b w σ) = ((‖planar i j b w σ‖ ^ (2 * m) : ℝ) : ℂ) := by
    rw [Fin.prod_univ_add]
    simp only [s,Fin.addCases_left,Fin.addCases_right,signed,ite_true,Bool.false_eq_true,ite_false,
      Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    rw [← mul_pow,Complex.mul_conj,Complex.normSq_eq_norm_sq,pow_mul]
    push_cast
    rfl
  rw [← h3]
  simp only [h1]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.prod_mul_distrib]
  push_cast
  rfl

/-- All even moments of a window of one plane. -/
theorem plane_moment (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    (b : Bool) (L m : ℕ) (hL : 1 ≤ L) : ∃ (C : ℝ) (R₀ : ℕ), 0 < C ∧ ∀ R ≥ R₀, ∀ (w : Site →₀ ℝ) (H : ℝ),
      0 ≤ H → w.support ⊆ box (L * R) → (∀ x, |w x| ≤ H / (R:ℝ) ^ 3) →
        ∫ σ, ‖planar i j b w σ / (unit i j ν R b : ℂ)‖ ^ (2 * m) ∂ν.toMeasure ≤ C * H ^ (2 * m) := by
  obtain ⟨C₀,hC₀,h1⟩ := mark_near h hij (by norm_num : (0:ℝ) ≤ 5/4) (m + m)
  obtain ⟨C₁,R₀,hC₁,h2⟩ := toll_loss h hij hf (hf.regular h hij)
  obtain ⟨C₂,hC₂,h3⟩ := cloud_sum L (m + m) hL
  refine ⟨C₀ * C₁ ^ (m + m) * C₂,max R₀ 1,by positivity,fun R hR w H hH hw hb => ?_⟩
  have hR0 : R₀ ≤ R := (le_max_left _ _).trans hR
  have hR1 : 1 ≤ R := (le_max_right _ _).trans hR
  have hR' : (0:ℝ) < R := by exact_mod_cast hR1
  have hT : 1 ≤ L * R := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have p := Growth.profile h hij
  have hu : 0 < unit i j ν R b := by
    unfold unit
    split_ifs
    · exact p.double_pos R
    · exact Real.sqrt_pos.mpr (p.pos R)
  set U := unit i j ν R b
  let s : Fin (m + m) → Bool := Fin.addCases (motive := fun _ => Bool) (fun _ => true) fun _ => false
  let X := Fintype.piFinset fun _ : Fin (m + m) => box (L * R)
  have hc (x : Fin (m + m) → Site) : Continuous fun σ : SpinConfiguration N =>
      ∏ k, (Mark.mk b (s k) (x k)).value i j σ := continuous_finsetProd _ fun k _ => continuous_mark_value _
  have e1 : ∫ σ, ‖planar i j b w σ / (U : ℂ)‖ ^ (2 * m) ∂ν.toMeasure =
      (U ^ (2 * m))⁻¹ * ∑ x ∈ X, (∏ k, w (x k)) *
        (∫ σ, ∏ k, (Mark.mk b (s k) (x k)).value i j σ ∂ν.toMeasure).re := by
    have e2 (σ : SpinConfiguration N) : ‖planar i j b w σ / (U : ℂ)‖ ^ (2 * m) =
        (U ^ (2 * m))⁻¹ * (∑ x ∈ X, ((∏ k, w (x k) : ℝ) : ℂ) *
          ∏ k, (Mark.mk b (s k) (x k)).value i j σ).re := by
      rw [← planar_power b w m hw σ,Complex.ofReal_re,norm_div,Complex.norm_real,
        Real.norm_of_nonneg hu.le,div_pow]
      ring
    simp only [e2]
    have i1 (x : Fin (m + m) → Site) : Integrable (fun σ => ((∏ k, w (x k) : ℝ) : ℂ) *
        ∏ k, (Mark.mk b (s k) (x k)).value i j σ) ν.toMeasure :=
      (continuous_const.mul (hc x)).integrable_of_hasCompactSupport (.of_compactSpace _)
    have e3 : ∫ σ, (∑ x ∈ X, ((∏ k, w (x k) : ℝ) : ℂ) * ∏ k, (Mark.mk b (s k) (x k)).value i j σ).re
        ∂ν.toMeasure = (∫ σ, ∑ x ∈ X, ((∏ k, w (x k) : ℝ) : ℂ) *
          ∏ k, (Mark.mk b (s k) (x k)).value i j σ ∂ν.toMeasure).re :=
      integral_re (integrable_finsetSum _ fun x _ => i1 x)
    rw [integral_const_mul,e3,integral_finsetSum _ fun x _ => i1 x,Complex.re_sum]
    refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
    rw [integral_const_mul,Complex.re_ofReal_mul]
  have e2 (x : Fin (m + m) → Site) : (U ^ (2 * m))⁻¹ * ((∏ k, w (x k)) *
      (∫ σ, ∏ k, (Mark.mk b (s k) (x k)).value i j σ ∂ν.toMeasure).re) ≤
        C₀ * C₁ ^ (m + m) * H ^ (2 * m) * ((1 / (R:ℝ) ^ 3) ^ (m + m) * ∏ k, throng (siteLoss (L * R)) x k) := by
    have g1 := h1 (fun k => ⟨b,s k,x k⟩) (nearest (L * R) x) (fun k => (nearest_spec hT x k).1)
      fun k l hkl => (nearest_spec hT x k).2.2.1 l hkl
    have g2 : ∏ k : Fin (m + m), |w (x k)| ≤ ∏ _k : Fin (m + m), (H / (R:ℝ) ^ 3) :=
      Finset.prod_le_prod₀ (fun k _ => abs_nonneg _) fun k _ => hb _
    have t0 (k : Fin (m + m)) : 0 ≤ toll i j ν (5/4) b (nearest (L * R) x k) := by
      unfold toll
      split_ifs
      · exact (p.envelope_pos (nearest_spec hT x k).1).le
      · exact Real.sqrt_nonneg _
    have g3 : (U ^ (2 * m))⁻¹ * ∏ k, toll i j ν (5/4) b (nearest (L * R) x k) ≤
        C₁ ^ (m + m) * ∏ k, throng (siteLoss (L * R)) x k := by
      have g4 : ∏ k, toll i j ν (5/4) b (nearest (L * R) x k) / U ≤
          ∏ k, C₁ * throng (siteLoss (L * R)) x k := Finset.prod_le_prod₀
        (fun k _ => div_nonneg (t0 k) hu.le) fun k _ => by
          obtain ⟨n1,n2,-,n4⟩ := nearest_spec hT x k
          exact (h2 L R _ b hL hR0 n1 n2).trans (mul_le_mul_of_nonneg_left n4 hC₁.le)
      rw [Finset.prod_div_distrib,Finset.prod_const,Finset.prod_mul_distrib,Finset.prod_const,
        Finset.card_univ,Fintype.card_fin] at g4
      have g6 : U ^ (2 * m) = U ^ (m + m) := by rw [two_mul]
      rw [g6,inv_mul_eq_div]
      exact g4
    have g5 : 0 ≤ ∏ k, toll i j ν (5/4) b (nearest (L * R) x k) := Finset.prod_nonneg fun k _ => t0 k
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at g2
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0 < (U ^ (2 * m))⁻¹),Finset.abs_prod]
    calc _ ≤ (U ^ (2 * m))⁻¹ * ((H / (R:ℝ) ^ 3) ^ (m + m) *
          (C₀ * ∏ k, toll i j ν (5/4) b (nearest (L * R) x k))) := by
          gcongr
      _ = (H / (R:ℝ) ^ 3) ^ (m + m) * C₀ * ((U ^ (2 * m))⁻¹ *
          ∏ k, toll i j ν (5/4) b (nearest (L * R) x k)) := by ring
      _ ≤ (H / (R:ℝ) ^ 3) ^ (m + m) * C₀ * (C₁ ^ (m + m) * ∏ k, throng (siteLoss (L * R)) x k) := by
          gcongr
      _ = _ := by
          rw [div_eq_mul_one_div,mul_pow,two_mul]
          ring
  rw [e1,Finset.mul_sum]
  calc _ ≤ ∑ x ∈ X, C₀ * C₁ ^ (m + m) * H ^ (2 * m) * ((1 / (R:ℝ) ^ 3) ^ (m + m) *
        ∏ k, throng (siteLoss (L * R)) x k) := Finset.sum_le_sum fun x _ => e2 x
    _ = C₀ * C₁ ^ (m + m) * H ^ (2 * m) * ∑ x ∈ X, (1 / (R:ℝ) ^ 3) ^ (m + m) *
        ∏ k, throng (siteLoss (L * R)) x k := (Finset.mul_sum _ _ _).symm
    _ ≤ C₀ * C₁ ^ (m + m) * H ^ (2 * m) * C₂ := by
        gcongr
        exact h3 R hR1
    _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
