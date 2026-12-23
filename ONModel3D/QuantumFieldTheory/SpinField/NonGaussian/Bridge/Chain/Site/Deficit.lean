module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site.Number

/-! The normalized reading of independent chains only falls when radii are removed. Its deficit is a nonnegative combination of deficits of residual readings, so it is monotone in all windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site

open MeasureTheory Signed
open scoped ENNReal
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Graph I E)
  {a ψ b w φ : I → ℝ} {α m : ℕ} {r : I → ℝ} {c : ℝ}
  {A A' : I → ℝ≥0∞} {F G : (I → ℕ) → ℝ≥0∞} {f h : (I → ℕ) → (I → ℕ) → ℝ≥0∞}

theorem lab_scale {s : ℝ≥0∞} (hA : ∀ i, A i ≤ s * A' i) (hF : ∀ p, F p ≤ G p) (k : ℕ) :
    lab A k F ≤ s^k * lab A' k G := by
  induction k generalizing F G with
  | zero => simpa [lab] using hF 0
  | succ k ih =>
    simp only [lab]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => (mul_le_mul' (hA i) (ih fun p => hF _)).trans_eq ?_
    rw [pow_succ']
    ring

theorem dbl_scale {s : ℝ≥0∞} (hA : ∀ i, A i ≤ s * A' i) (hF : ∀ p, F p ≤ G p) (k : ℕ) :
    dbl A k F ≤ s^k * dbl A' k G := by
  induction k generalizing F G with
  | zero => simpa [dbl] using hF 0
  | succ k ih =>
    simp only [dbl]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => (mul_le_mul' (hA i) (ih fun p => hF _)).trans_eq ?_
    rw [pow_succ']
    ring

/-- The combination of neutral terms carried by α ordinary and m marked chains. -/
def share (a ψ b : I → ℝ) (α m : ℕ) (f : (I → ℕ) → (I → ℕ) → ℝ≥0∞) : ℝ≥0∞ :=
  ((α+2*m).factorial : ℝ≥0∞)⁻¹ * tally (fun i => ENNReal.ofReal (a i))
    (fun i => ENNReal.ofReal (ψ i)) α m fun u => lab (fun i => ENNReal.ofReal (b i)) (α+2*m) (f u)

theorem share_add (f h : (I → ℕ) → (I → ℕ) → ℝ≥0∞) :
    share a ψ b α m (fun u v => f u v + h u v) = share a ψ b α m f + share a ψ b α m h := by
  simp only [share,tally,lab_add,dbl_add,mul_add]

theorem share_mul (s : ℝ≥0∞) (f : (I → ℕ) → (I → ℕ) → ℝ≥0∞) :
    share a ψ b α m (fun u v => s * f u v) = s * share a ψ b α m f := by
  simp only [share,lab_mul,tally_mul,mul_left_comm s]

theorem share_scale (hc : 0 ≤ c) (ha : a ≤ c • w) (hψ : ψ ≤ c • φ) (hb : b ≤ c • w)
    (f : (I → ℕ) → (I → ℕ) → ℝ≥0∞) :
    share a ψ b α m f ≤ ENNReal.ofReal c^(2*α+3*m) * share w φ w α m f := by
  have hs {u v : I → ℝ} (h : u ≤ c • v) (i : I) :
      ENNReal.ofReal (u i) ≤ ENNReal.ofReal c * ENNReal.ofReal (v i) :=
    (ENNReal.ofReal_le_ofReal (h i)).trans_eq (ENNReal.ofReal_mul hc)
  have h₁ (u : I → ℕ) := lab_scale (hs hb) (fun v => le_refl (f u v)) (α+2*m)
  have h₂ : tally (fun i => ENNReal.ofReal (a i)) (fun i => ENNReal.ofReal (ψ i)) α m
      (fun u => lab (fun i => ENNReal.ofReal (b i)) (α+2*m) (f u)) ≤
        ENNReal.ofReal c^α * (ENNReal.ofReal c^m * (ENNReal.ofReal c^(α+2*m) *
          tally (fun i => ENNReal.ofReal (w i)) (fun i => ENNReal.ofReal (φ i)) α m
            fun u => lab (fun i => ENNReal.ofReal (w i)) (α+2*m) (f u))) := by
    rw [← tally_mul]
    refine (lab_scale (hs ha) (fun u => dbl_scale (hs hψ) (fun v => h₁ (u+v)) m) α).trans_eq ?_
    rw [lab_mul]
    rfl
  refine (mul_le_mul_right h₂ _).trans_eq ?_
  rw [share,show 2*α+3*m = α+(m+(α+2*m)) by ring,pow_add,pow_add]
  ring

theorem share_continuous {X : Type*} [TopologicalSpace X]
    {f : X → (I → ℕ) → (I → ℕ) → ℝ≥0∞} (hf : ∀ u v, Continuous fun x => f x u v) :
    Continuous fun x => share a ψ b α m (f x) := by
  have hl (A : I → ℝ≥0∞) (hA : ∀ i, A i ≠ ∞) (k : ℕ) {F : X → (I → ℕ) → ℝ≥0∞}
      (hF : ∀ p, Continuous fun x => F x p) : Continuous fun x => lab A k (F x) := by
    induction k generalizing F with
    | zero => exact hF 0
    | succ k ih => exact continuous_finsetSum _ fun i _ =>
        (ENNReal.continuous_const_mul (hA i)).comp (ih fun p => hF _)
  have hd (A : I → ℝ≥0∞) (hA : ∀ i, A i ≠ ∞) (k : ℕ) {F : X → (I → ℕ) → ℝ≥0∞}
      (hF : ∀ p, Continuous fun x => F x p) : Continuous fun x => dbl A k (F x) := by
    induction k generalizing F with
    | zero => exact hF 0
    | succ k ih => exact continuous_finsetSum _ fun i _ =>
        (ENNReal.continuous_const_mul (hA i)).comp (ih fun p => hF _)
  have ht (u : I → ℝ) (i : I) : ENNReal.ofReal (u i) ≠ ∞ := ENNReal.ofReal_ne_top
  exact (ENNReal.continuous_const_mul (ENNReal.inv_ne_top.mpr
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))).comp
      (hl _ (ht a) _ fun u => hd _ (ht ψ) _ fun v => hl _ (ht b) _ fun n => hf (u+v) n)

theorem share_top (hf : ∀ u v, f u v ≠ ∞) : share a ψ b α m f ≠ ∞ := by
  have hl {A : I → ℝ≥0∞} (hA : ∀ i, A i ≠ ∞) (k : ℕ) {F : (I → ℕ) → ℝ≥0∞} (hF : ∀ p, F p ≠ ∞) :
      lab A k F ≠ ∞ := by
    induction k generalizing F with
    | zero => exact hF 0
    | succ k ih => exact ENNReal.sum_ne_top.mpr fun i _ => ENNReal.mul_ne_top (hA i) (ih fun p => hF _)
  have hd {A : I → ℝ≥0∞} (hA : ∀ i, A i ≠ ∞) (k : ℕ) {F : (I → ℕ) → ℝ≥0∞} (hF : ∀ p, F p ≠ ∞) :
      dbl A k F ≠ ∞ := by
    induction k generalizing F with
    | zero => exact hF 0
    | succ k ih => exact ENNReal.sum_ne_top.mpr fun i _ => ENNReal.mul_ne_top (hA i) (ih fun p => hF _)
  have ht (u : I → ℝ) (i : I) : ENNReal.ofReal (u i) ≠ ∞ := ENNReal.ofReal_ne_top
  exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) (hl (ht a) _ fun u => hd (ht ψ) _ fun v =>
      hl (ht b) _ fun n => hf (u+v) n)

/-- The deficit of one residual reading. -/
def lost (r : I → ℝ) (u v : I → ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Sector.residual g 1 u v - Sector.residual g r u v)

/-- The deficit of independent chains below unit radii. -/
def deficit (a ψ b : I → ℝ) (α m : ℕ) (r : I → ℝ) : ℝ≥0∞ := share a ψ b α m (lost g r)

/-- The deficit weighted by the vacuum. -/
def gap (a ψ b : I → ℝ) (α m : ℕ) : Reading I := fun r => Z g r * deficit g a ψ b α m r

theorem chains_share (hr : 0 ≤ r) : chains g a ψ b α m r =
    Z g r * share a ψ b α m fun u v => ENNReal.ofReal (Sector.residual g r u v) := by
  have h := zeroth_eq g a ψ b α m _ rfl hr
  have hz : zeroth g a ψ b α (α+2*m) m r = Z g r * tally (fun i => ENNReal.ofReal (a i))
      (fun i => ENNReal.ofReal (ψ i)) α m fun u => lab (fun i => ENNReal.ofReal (b i)) (α+2*m)
        fun v => ENNReal.ofReal (Sector.residual g r u v) := by
    rw [← tally_mul]
    simp only [← lab_mul,zeroth,word,add_zero]
    rfl
  have h₀ : ((α+2*m).factorial : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [share,mul_left_comm,← hz,h,← mul_assoc,ENNReal.inv_mul_cancel h₀ (ENNReal.natCast_ne_top _),
    one_mul]

/-- The reading and its deficit add up to the value at unit radii. -/
theorem chains_gap (hr : 0 ≤ r) (hu : r ≤ 1) :
    chains g a ψ b α m r + gap g a ψ b α m r = chains g a ψ b α m 1 / Z g 1 * Z g r := by
  have hs (u v : I → ℕ) : ENNReal.ofReal (Sector.residual g r u v) + lost g r u v =
      ENNReal.ofReal (Sector.residual g 1 u v) := by
    rw [lost,← ENNReal.ofReal_add (Sector.residual_nonneg ..)
      (sub_nonneg.mpr (Sector.residual_mono g hu u v)),add_sub_cancel]
  rw [chains_share g hr,chains_share g zero_le_one,gap,deficit,← mul_add,← share_add,
    mul_comm (Z g 1),mul_div_assoc,ENNReal.div_self (Z_pos g 1).ne' (Z_top g 1),mul_one,mul_comm]
  simp only [hs]

theorem deficit_continuous (a ψ b : I → ℝ) (α m : ℕ) : Continuous (deficit g a ψ b α m) :=
  share_continuous fun u v => ENNReal.continuous_ofReal.comp
    (continuous_const.sub (Sector.continuous_residual g u v))

theorem measurable_gap (a ψ b : I → ℝ) (α m : ℕ) : Measurable (gap g a ψ b α m) :=
  (measurable_Z g).mul (deficit_continuous ..).measurable

theorem deficit_le (hr : 0 ≤ r) (hu : r ≤ 1) :
    deficit g a ψ b α m r ≤ chains g a ψ b α m 1 / Z g 1 := by
  have h := (le_add_left le_rfl).trans_eq (chains_gap g (a := a) (ψ := ψ) (b := b) (α := α)
    (m := m) hr hu)
  rw [gap,mul_comm] at h
  exact (ENNReal.mul_le_mul_iff_left (Z_pos g r).ne' (Z_top g r)).mp h

theorem deficit_top (r : I → ℝ) : deficit g a ψ b α m r ≠ ∞ :=
  share_top fun _ _ => ENNReal.ofReal_ne_top

/-- Windows below c times the base windows have a deficit below a power of c times its deficit. -/
theorem gap_scale (hc : 0 ≤ c) (ha : a ≤ c • w) (hψ : ψ ≤ c • φ) (hb : b ≤ c • w) (r : I → ℝ) :
    gap g a ψ b α m r ≤ ENNReal.ofReal c^(2*α+3*m) * gap g w φ w α m r :=
  (mul_le_mul_right (share_scale hc ha hψ hb _) _).trans_eq (mul_left_comm ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site
end
