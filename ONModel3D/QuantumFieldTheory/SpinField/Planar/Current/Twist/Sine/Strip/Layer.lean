module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Strip.Slab

/-! Packing a half-space into differences of two planar tiles.
The outer tile has at most four times as many sites as the inner one. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Strip

open MeasureTheory ProbabilityTheory Finset StatisticalMechanics
open PhaseDiagram PhaseDiagram.Decay.Product.Axis PhaseDiagram.Decay.Radial

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {φ : Spin N → ℝ} {T : Site → ℝ}

private def atHeight (q : Site) (R : ℕ) (p : ℕ × Site) : Site :=
  q - p.2 + Pi.single 0 (↑(p.1 + R) : ℤ)

private theorem reindex (A : Finset Site) (hA : ∀ q ∈ A, q 0 = 0) (R d : ℕ) :
    ∑ n ∈ range (d+1), slab T A (n+R) =
      ∑ q ∈ A, ∑ x ∈ ((range (d+1)) ×ˢ A).image (atHeight q R), T x := by
  unfold slab
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  have hi : Set.InjOn (atHeight q R) ((range (d+1)) ×ˢ A : Finset (ℕ × Site)) := by
    rintro ⟨s,x⟩ hx ⟨t,y⟩ hy he
    change (s,x) ∈ (range (d+1)) ×ˢ A at hx
    change (t,y) ∈ (range (d+1)) ×ˢ A at hy
    have hx' := hA x (mem_product.mp hx).2
    have hy' := hA y (mem_product.mp hy).2
    have hc := congrFun he 0
    simp only [atHeight,Pi.add_apply,Pi.sub_apply,Pi.single_eq_same,hx',hy',sub_zero] at hc
    have hst : s = t := by omega
    subst t
    unfold atHeight at he
    exact Prod.ext rfl (sub_right_injective (add_right_cancel he))
  rw [sum_image hi,sum_product]
  rfl

theorem ceiling (h : IsReading ν φ T) (hs : Summable T)
    {A : Finset Site} (hA : ∀ q ∈ A, q 0 = 0) (d : ℕ) :
    ∑ n ∈ range (d+1), slab T A n ≤ (A.card : ℝ) * ∑' x, T x := by
  have hr := reindex (T := T) A hA 0 d
  simp only [Nat.add_zero] at hr
  rw [hr,← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun _ _ => hs.sum_le_tsum _ fun x _ => h.nonneg x

private theorem zero_tile (d : ℕ) (q : Site) (hq : q ∈ tile 0 d) : q 0 = 0 := by
  simpa using (mem_tile hq).1

private theorem inclusion {d R : ℕ} {F : Finset Site} (hd : ∀ x ∈ F, rad x ≤ d)
    (hR : ∀ x ∈ F, (R : ℤ) ≤ x 0) {q : Site} (hq : q ∈ tile 0 d) :
    F ⊆ ((range (d+1)) ×ˢ (tile 0 (2*d))).image (atHeight q R) := by
  intro x hx
  let n := (x 0).toNat - R
  let v : Site := Pi.single 0 (↑(n+R) : ℤ)
  have hn := hR x hx
  have hz := (natAbs_le_rad x 0).trans (hd x hx)
  have he : (↑(n+R) : ℤ) = x 0 := by dsimp [n]; omega
  refine mem_image.mpr ⟨(n,q + v - x),mem_product.mpr ⟨mem_range.mpr (by dsimp [n]; omega),?_⟩,?_⟩
  · refine Fintype.mem_piFinset.mpr fun i => ?_
    by_cases hi : i = 0
    · subst i
      simp [v,zero_tile _ _ hq,he]
    · rw [ite_eq_right hi,mem_Icc]
      have hiq := (mem_tile hq).2 i hi
      have hix := (natAbs_le_rad x i).trans (hd x hx)
      simp only [Pi.sub_apply,Pi.add_apply,v,Pi.single_eq_of_ne hi]
      omega
  · change q - (q + v - x) + v = x
    abel

theorem floor (h : IsReading ν φ T) {d R : ℕ} {F : Finset Site}
    (hd : ∀ x ∈ F, rad x ≤ d) (hR : ∀ x ∈ F, (R : ℤ) ≤ x 0) :
    ((tile 0 d).card : ℝ) * (∑ x ∈ F, T x) ≤
      ∑ n ∈ range (d+1), slab T (tile 0 (2*d)) (n+R) := by
  rw [reindex _ (zero_tile _) R d,← nsmul_eq_mul]
  have ht : tile 0 d ⊆ tile 0 (2*d) := by
    intro q hq
    refine Fintype.mem_piFinset.mpr fun i => ?_
    by_cases hi : i = 0
    · subst i
      simp [zero_tile _ _ hq]
    · rw [ite_eq_right hi,mem_Icc]
      have := (mem_tile hq).2 i hi
      omega
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg ht (fun q _ _ =>
    sum_nonneg fun _ _ => h.nonneg _))
  exact card_nsmul_le_sum _ _ _ fun q hq =>
    sum_le_sum_of_subset_of_nonneg (inclusion hd hR hq) fun _ _ _ => h.nonneg _

theorem half (h : IsReading ν φ T) (hs : Summable T)
    {a M : ℝ} (ha : 0 ≤ a) (he : ∀ x, T x * Real.exp (a * rad x) ≤ M)
    {R : ℕ} (hR : 64 ≤ a * R) {F : Finset Site} (hf : ∀ x ∈ F, (R : ℤ) ≤ x 0) :
    16 * (∑ x ∈ F, T x) ≤ ∑' x, T x := by
  let d := F.sup rad
  have hd (x : Site) (hx : x ∈ F) : rad x ≤ d := le_sup (f := rad) hx
  have ht := floor h hd hf
  have hu := ceiling h hs (zero_tile (2*d)) d
  have hc : ((tile 0 (2*d)).card : ℝ) ≤ 4 * (tile 0 d).card := by
    rw [card_tile,card_tile]
    push_cast
    nlinarith only [Nat.cast_nonneg (α := ℝ) d]
  have hp : 0 < ((tile 0 d).card : ℝ) := by rw [card_tile]; positivity
  refine le_of_mul_le_mul_left ?_ (mul_pos (by norm_num : (0:ℝ) < 4) hp)
  calc
    _ = 64 * (((tile 0 d).card : ℝ) * ∑ x ∈ F, T x) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ht (by norm_num)
    _ ≤ ∑ n ∈ range (d+1), slab T (tile 0 (2*d)) n := by
      rw [mul_sum]
      exact sum_le_sum fun n _ => step h (zero_tile _) ha he hR n
    _ ≤ _ := hu.trans (mul_le_mul_of_nonneg_right hc (tsum_nonneg h.nonneg))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Strip
