module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Displace.Read

/-! A fixed chance to displace the endpoint removes the same
fraction of the ordinary paths, also when conditioning on all
the previous unsuccessful tests. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Displace

open NonGaussian.Bridge (response response_nonneg row row_compare tested tested_cons
  Cut Entry Entered)
open NonGaussian.Height (tile enlarged_congr enlarged_self)
open NonGaussian.Height.Normal (Form)
open scoped ENNReal

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {g : NonGaussian.Bridge.Graph I E} {q : I → ℝ} {a b : I} {T : Finset I}
    {loc : I → Site} {P : Site → I} {x : Site}
    {α K p : ℝ} {A : Form} {z : ℕ × ℕ} {L : List (ℕ × ℕ)}

theorem Whole.complement (h : Whole loc P T z.1 x) :
    row g q a T (event (child loc K z.2) (good loc T A α (2^z.1) z.2)) +
      row g q a T (skip loc K A α z) = row g q a T (fun _ _ => 1) := by
  rw [row,row,row,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [tested,tested,tested,← tsum_add]
  refine tsum_congr fun w => ?_
  have he : seen loc K A α z i w ↔
      Early (child loc K z.2) (good loc T A α (2^z.1) z.2) i w := by
    unfold seen Early good transverseAt
    simp only [h.exact,(h.exact i).mp hi]
  rw [← add_mul,skip,event,← he]
  split <;> simp

theorem Whole.skip_le (h : Whole loc P T z.1 x) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hq : 0 ≤ q)
    (hd : ENNReal.ofReal (p * total g q a T) ≤
      row g q a T (event (child loc K z.2) (good loc T A α (2^z.1) z.2))) :
    row g q a T (skip loc K A α z) ≤
      ENNReal.ofReal (1-p) * row g q a T (fun _ _ => 1) := by
  have h₀ : 0 ≤ total g q a T := Finset.sum_nonneg fun _ _ => response_nonneg ..
  refine (ENNReal.add_le_add_iff_left
    (a := ENNReal.ofReal (p * total g q a T)) ENNReal.ofReal_ne_top).mp ?_
  refine (add_le_add hd le_rfl).trans (h.complement.le.trans ?_)
  rw [row_one g hq]
  change ENNReal.ofReal (total g q a T) ≤ ENNReal.ofReal (p * total g q a T) +
    ENNReal.ofReal (1-p) * ENNReal.ofReal (total g q a T)
  rw [← ENNReal.ofReal_mul (sub_nonneg.mpr hp'),← ENNReal.ofReal_add
      (mul_nonneg hp h₀) (mul_nonneg (sub_nonneg.mpr hp') h₀)]
  exact ENNReal.ofReal_le_ofReal (by unfold total; linarith)

theorem immediate {hit : I → Prop} (ha : hit a)
    (W V : I → List I → ℝ≥0∞) (R : Entry hit → ℝ≥0∞)
    (hw : ∀ b ∈ T, ∀ p v, W b (Cut.word p v) = R p * V b (p.val.2::v)) :
    row g q a T W =
      R ⟨([],a),ha,by simp,by simp⟩ * row g q a T V := by
  rw [row,row,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [tested_cons,tested_cons,← ENNReal.tsum_mul_left]
  refine tsum_congr fun v => ?_
  rw [← mul_assoc]
  exact congrArg (· * _) (hw i hi ⟨([],a),ha,by simp,by simp⟩ v)


theorem conditional (hq : 0 ≤ q) (hK : 2 ≤ K) (hz : z.2 ≤ z.1)
    (hL : ∀ t ∈ L, z.1 ≤ t.2 ∧ t.2 ≤ t.1)
    (a b : I) (hb : ∀ i ∈ T, tile z.1 (loc i) = tile z.1 (loc b))
    (h : ∀ j u, 0 ≤ u → u ≤ q → (∀ i, child loc K z.1 b i → u i = q i) →
      row g u j T (skip loc K A α z) ≤
        ENNReal.ofReal (1-p) * row g u j T (fun _ _ => 1)) :
    row g q a T (miss loc K A α (z::L)) ≤ ENNReal.ofReal (1-p) * row g q a T (miss loc K A α L) := by
  let R := fun u : Entry (child loc K z.1 b) => miss loc K A α L b (Cut.word u [])
  have h₀ (i) (hi : i ∈ T) (u : Entry (child loc K z.1 b)) (v : List I) :
      miss loc K A α L i (Cut.word u v) = R u * 1 := by
    rw [mul_one]
    exact miss_at hK (hb i hi) hL u
  have h₁ (i) (hi : i ∈ T) (u : Entry (child loc K z.1 b)) (v : List I) :
      miss loc K A α (z::L) i (Cut.word u v) = R u * skip loc K A α z i (u.val.2::v) := by
    rw [miss_cons,h₀ i hi,mul_one,skip_drop hK hz (hb i hi)]
  by_cases ha : child loc K z.1 b a
  · rw [immediate ha _ _ R h₁,immediate ha (miss loc K A α L) (fun _ _ => 1) R h₀,
      mul_left_comm (ENNReal.ofReal _)]
    exact mul_le_mul_right (h a q hq le_rfl (fun _ _ => rfl)) _
  refine row_compare g hq ha T T ?_ _ _ _ (fun _ _ => 1) R _ h₁
    (fun i hi u v => (h₀ i hi u v).ge)
    (fun j r hu => h j r hu.nonnegative hu.decrease hu.intact)
  intro i hi
  exact (enlarged_congr (hb i hi)).mp (enlarged_self (by linarith only [hK]) _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Displace
