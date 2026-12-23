module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Panel.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Projection.Expansion

/-! Finite lists of magnetic windows select the ordinary legs of each sign. The even real moments are fixed binomial sums of these signed readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Signed

open MeasureTheory
open StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LeeYang (mean)
open StatisticalMechanics.LayerBridge.Capacity (mean_const_mul)
open Sector Projection Prediction
open scoped ComplexConjugate
variable {I J E : Type} [Fintype I] [DecidableEq I] [Fintype E] {g : Graph I E}
  {w q r : I → ℝ} {l A B : List (I → ℝ)} {p n : I → ℕ} {F G : (I → ℕ) → ℝ} {C : ℝ}

/-- Sum one label for each window in the list. -/
def legs : List (I → ℝ) → ((I → ℕ) → ℝ) → ℝ
  | [], F => F 0
  | f :: l, F => ∑ i, f i * legs l (fun p => F (p + Pi.single i 1))

theorem legs_replicate (w : I → ℝ) (k : ℕ) (F : (I → ℕ) → ℝ) :
    legs (List.replicate k w) F = labelSum w k F := by
  induction k generalizing F with
  | zero => rfl
  | succ k ih => exact Finset.sum_congr rfl fun i _ => congrArg (w i * ·) (ih _)

theorem legs_sub (l : List (I → ℝ)) (F G : (I → ℕ) → ℝ) :
    legs l (fun p => F p - G p) = legs l F - legs l G := by
  induction l generalizing F G with
  | nil => rfl
  | cons f l ih => simp only [legs,ih,mul_sub,Finset.sum_sub_distrib]

theorem legs_congr (l : List (I → ℝ)) (h : ∀ p, ∑ i, p i = l.length → F p = G p) :
    legs l F = legs l G := by
  induction l generalizing F G with
  | nil => exact h 0 (by simp)
  | cons f l ih =>
    refine Finset.sum_congr rfl fun i _ => congrArg (f i * ·) (ih fun p hp => h _ ?_)
    simp [Finset.sum_add_distrib,hp]

theorem legs_zero (l : List (I → ℝ)) : legs l (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons f l ih => simp [legs,ih]

theorem legs_nonneg (hl : ∀ f ∈ l, 0 ≤ f) (h : ∀ p, 0 ≤ F p) : 0 ≤ legs l F := by
  induction l generalizing F with
  | nil => exact h 0
  | cons f l ih =>
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hl f List.mem_cons_self i)
      (ih (fun a ha => hl a (List.mem_cons_of_mem _ ha)) fun p => h _)

theorem continuous_legs {T : Type*} [TopologicalSpace T] (l : List (I → ℝ))
    {F : (I → ℕ) → T → ℝ} (h : ∀ p, Continuous (F p)) :
    Continuous fun x => legs l (fun p => F p x) := by
  induction l generalizing F with
  | nil => exact h 0
  | cons f l ih => exact continuous_finsetSum _ fun i _ => continuous_const.mul (ih fun p => h _)

/-- Windows below a common multiple of w cost the same power of that multiple. -/
theorem legs_le (hC : 0 ≤ C) (hw : 0 ≤ w) (hl : ∀ f ∈ l, 0 ≤ f ∧ f ≤ C • w)
    (h : ∀ p, 0 ≤ F p) (hG : ∀ p, F p ≤ G p) :
    legs l F ≤ C ^ l.length * labelSum w l.length G := by
  induction l generalizing F G with
  | nil => simpa [legs] using hG 0
  | cons f l ih =>
    rw [legs,List.length_cons,labelSum_succ,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    obtain ⟨hf,hu⟩ := hl f List.mem_cons_self
    have hh := ih (F := fun p => F (p + Pi.single i 1)) (G := fun p => G (p + Pi.single i 1))
      (fun a ha => hl a (List.mem_cons_of_mem _ ha)) (fun _ => h _) (fun _ => hG _)
    have hs : 0 ≤ C ^ l.length * labelSum w l.length (fun p => G (p + Pi.single i 1)) :=
      mul_nonneg (by positivity) (labelSum_nonneg hw _ fun _ => (h _).trans (hG _))
    refine (mul_le_mul (hu i) hh (legs_nonneg (fun a ha =>
      (hl a (List.mem_cons_of_mem _ ha)).1) fun _ => h _) (mul_nonneg hC (hw i))).trans_eq ?_
    rw [pow_succ,Pi.smul_apply,smul_eq_mul]
    ac_rfl

/-- The reading with prescribed legs p and n and with one further positive or negative
ordinary leg for each window in the two lists. -/
def signed (g : Graph I E) (A B : List (I → ℝ)) (p n : I → ℕ) (r : I → ℝ) :=
  legs A fun u => legs B fun v => residual g r (u+p) (v+n)

theorem signed_nil (g : Graph I E) (p n : I → ℕ) (r : I → ℝ) :
    signed g [] [] p n r = residual g r p n := by simp [signed,legs]

theorem signed_nonneg (hA : ∀ f ∈ A, 0 ≤ f) (hB : ∀ f ∈ B, 0 ≤ f) (p n : I → ℕ) (r : I → ℝ) :
    0 ≤ signed g A B p n r :=
  legs_nonneg hA fun _ => legs_nonneg hB fun _ => residual_nonneg ..

theorem continuous_signed (g : Graph I E) (A B : List (I → ℝ)) (p n : I → ℕ) :
    Continuous (signed g A B p n) :=
  continuous_legs A (F := fun u r => legs B fun v => residual g r (u+p) (v+n)) fun _ =>
    continuous_legs B (F := fun v r => residual g r _ (v+n)) fun _ => continuous_residual ..

theorem signed_sub (g : Graph I E) (A B : List (I → ℝ)) (p n : I → ℕ) (q r : I → ℝ) :
    signed g A B p n q - signed g A B p n r =
      legs A fun u => legs B fun v => residual g q (u+p) (v+n) - residual g r (u+p) (v+n) := by
  simp only [signed,legs_sub]

theorem signed_mono (hA : ∀ f ∈ A, 0 ≤ f) (hB : ∀ f ∈ B, 0 ≤ f) (p n : I → ℕ) (h : r ≤ q) :
    signed g A B p n r ≤ signed g A B p n q := by
  rw [← sub_nonneg,signed_sub]
  exact legs_nonneg hA fun _ => legs_nonneg hB fun _ => sub_nonneg.mpr (residual_mono g h _ _)

/-- One sector of the binomial expansion, before the spin average. -/
def sector (w q : I → ℝ) (c d : ℕ) (p n : I → ℕ) (σ : I → Spin 2) :=
  (planar w q (XY.points I σ) ^ c * (conj (planar w q (XY.points I σ)) ^ d *
    Clone.term q p n (XY.points I σ))).re

theorem sector_eq (w q : I → ℝ) (c d : ℕ) (p n : I → ℕ) (σ : I → Spin 2) :
    sector w q c d p n σ =
      labelSum w c fun u => labelSum w d (fun v => atom q (u+p) (v+n) σ) := by
  have he (u : I → ℕ) : labelSum w d (fun v => atom q u (v+n) σ) =
      (conj (planar w q (XY.points I σ))^d * Clone.term q u n (XY.points I σ)).re :=
    back q w (XY.points I σ) d u n
  simp_rw [he,front]
  rfl

theorem continuous_sector (w q : I → ℝ) (c d : ℕ) (p n : I → ℕ) :
    Continuous (sector w q c d p n) := by
  rw [funext (sector_eq w q c d p n)]
  exact continuous_labelSum w c (F := fun u σ => labelSum w d (fun v => atom q (u+p) (v+n) σ))
    fun u => continuous_labelSum w d (F := fun v => atom q (u+p) (v+n)) (fun _ => continuous_atom ..)

theorem sector_mean (g : Graph I E) (w q : I → ℝ) (c d : ℕ) (p n : I → ℕ) :
    mean (LY.energy g q) (sector w q c d p n) =
      signed g (.replicate c w) (.replicate d w) p n q := by
  have h := (LY.admits g q).1
  rw [funext (sector_eq w q c d p n),signed,legs_replicate]
  simp_rw [legs_replicate]
  rw [← linear_label _ h w c
    (F := fun u σ => labelSum w d (fun v => atom q (u+p) (v+n) σ))
    (fun u => continuous_labelSum w d (F := fun v => atom q (u+p) (v+n)) (fun _ => continuous_atom ..))]
  refine congrArg (labelSum w c) (funext fun u => ?_)
  rw [← linear_label _ h w d (F := fun v => atom q (u+p) (v+n)) (fun _ => continuous_atom ..)]
  exact congrArg (labelSum w d) (funext fun v => LY.moment_eq g q _ _)

/-- The even real moment is the binomial sum over the signs of its ordinary legs. -/
theorem tilted_signed (g : Graph I E) (w q : I → ℝ) (p n : I → ℕ) (a : ℕ) :
    Probe.pairing a * Probe.tilted g w q p n a = ∑ c ∈ Finset.range (2*a+1),
      ((2*a).choose c : ℝ) * signed g (.replicate c w) (.replicate (2*a-c) w) p n q := by
  have h := (LY.admits g q).1
  rw [Probe.tilted,mul_div_cancel₀ _ (Probe.pairing_pos a).ne',Probe.moment]
  have he : (fun σ => Probe.field w q σ ^ (2*a) * atom q p n σ) = fun σ =>
      ∑ c ∈ Finset.range (2*a+1), ((2*a).choose c : ℝ) * sector w q c (2*a-c) p n σ := by
    funext σ
    rw [Probe.field,mul_pow,← planar_re,mul_assoc]
    exact expand _ _ _
  rw [he,linear_sum _ h _ _ fun c => continuous_sector ..]
  exact Finset.sum_congr rfl fun c _ => congrArg _ (sector_mean ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Signed
end
