module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Net.Factor

/-! Disintegrate the arrow sum over the core and then the number of pairs.
Test functions insensitive to pairs on the selected edge can be pulled
through the inner sum, even if they depend on its signed current. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Net

open Five.Angular (Flow)
open Arrow (net total law avg moment)

variable {V E : Type} {k : E} {F G : Flow E → ℝ}

def Fixed (k : E) (F : Flow E → ℝ) : Prop :=
  ∀ p q, net p k = net q k →
    (∀ i, i ≠ k → ∀ b, p (i,b) = q (i,b)) → F p = F q

theorem fixed_const (k : E) (a : ℝ) : Fixed k (fun _ => a) := fun _ _ _ _ => rfl

theorem fixed_net (k : E) (f : ℤ → ℝ) : Fixed k (fun m => f (net m k)) :=
  fun _ _ h _ => congrArg f h

theorem fixed_total {i : E} (hi : i ≠ k) : Fixed k (fun m => (total m i : ℝ)) := by
  intro p q _ h
  simp only [total, PhaseDiagram.XY.Current.count, h i hi]

theorem Fixed.mul (h : Fixed k F) (g : Fixed k G) : Fixed k (fun m => F m * G m) :=
  fun p q hn hh => congrArg₂ (· * ·) (h p q hn hh) (g p q hn hh)

variable [DecidableEq E]

theorem Fixed.fill_eq (h : Fixed k F) (m : Core k) (n : ℕ) : F (fill m n) = F m.val :=
  h _ _ (congrFun (fill_net m n) k) (fun _ hi => fill_other m n hi)

/-- The unnormalized conditional integral at the chosen edge. -/
def block (d : ℝ) (F : Flow E → ℝ) (m : Core k) : ℝ :=
  ∑' n, Bessel.term d (order m) n * F (fill m n)

theorem block_fixed (d : ℝ) (h : Fixed k F) (m : Core k) :
    block d F m = Bessel.I d (order m) * F m.val := by
  simp only [block, h.fill_eq, tsum_mul_right, Bessel.I]

theorem block_mul_fixed (d : ℝ) (h : Fixed k F) (G : Flow E → ℝ) (m : Core k) :
    block d (fun p => F p * G p) m = F m.val * block d G m := by
  simp only [block, h.fill_eq, mul_left_comm _ (F m.val), tsum_mul_left]

theorem block_count {d : ℝ} (hd : 0 < d) (m : Core k) :
    block d (fun p => (total p k : ℝ)) m =
      Bessel.I d (order m) * Bessel.psi d (order m) := by
  simp only [block, fill_total]
  exact (Bessel.hasSum_psi hd _).tsum_eq

theorem block_exp (d s : ℝ) (m : Core k) :
    block d (fun p => Real.exp (s * total p k)) m = Bessel.I (d * Real.exp s) (order m) := by
  simp only [block, fill_total]
  exact (Bessel.hasSum_exp d s _).tsum_eq

variable [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V} {J t : E → ℝ}

theorem avg_blocks (k : E) (hF : moment u v J t F) :
    HasSum (fun m : Core k => background u v J t m * block (J k) F m) (avg u v J t F) := by
  let f := fun m => law u v J t m * F m
  have hs : Summable (f ∘ split k) := (split k).summable_iff.mpr hF
  have ht := hs.prod.hasSum
  rw [← hs.tsum_prod] at ht
  change HasSum _ (∑' p, f (split k p)) at ht
  rw [(split k).tsum_eq] at ht
  refine ht.congr_fun fun m => ?_
  change _ = ∑' n, law u v J t (fill m n) * F (fill m n)
  simp only [factor, mul_assoc, block, tsum_mul_left]

theorem avg_eq (k : E) (hF : moment u v J t F) (hG : moment u v J t G)
    (h : ∀ m : Core k, block (J k) F m = block (J k) G m) :
    avg u v J t F = avg u v J t G := by
  rw [← (avg_blocks k hF).tsum_eq, ← (avg_blocks k hG).tsum_eq]
  simp only [h]

theorem avg_le (hJ : ∀ e, 0 ≤ J e) (hk : 0 < J k)
    (hF : moment u v J t F) (hG : moment u v J t G)
    (h : ∀ m : Core k, block (J k) F m ≤ block (J k) G m) :
    avg u v J t F ≤ avg u v J t G :=
  hasSum_le (fun m => mul_le_mul_of_nonneg_left (h m) (background_nonneg u v hJ t hk m))
    (avg_blocks k hF) (avg_blocks k hG)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Net
end
