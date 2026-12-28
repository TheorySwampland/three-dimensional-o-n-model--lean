module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Trial.Word
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Wave.Variation

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Displace.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Displace.Support

/-! Several ordinary displacement trials use the same direction.
Only one new height is needed after choosing a successful point.
The list is written from the smallest trial to the largest. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Displace

open NonGaussian.Bridge (response response_mono response_nonneg row)
open NonGaussian.Bridge.Prediction (region region_mono)
open NonGaussian.Height (tile enlarged enlarged_nested enlarged_congr)
open NonGaussian.Height.Normal (Form)
open NonGaussian.Height.Local (centered)
open Scaling.Thermal Scaling.Thermal.Length StatisticalMechanics.PhaseDiagram
open Critical (slidingConstant slidingConstant_pos)
open scoped ENNReal

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : NonGaussian.Bridge.Graph I E) (q : I → ℝ)
    (loc : I → Site) (P : Site → I) (T : Finset I)
    (β : Band) (Z : Finset Site) (x : Site)

structure Intact (K : ℝ) (H N : ℕ) : Prop extends Whole loc P T N x where
  nonnegative : 0 ≤ q
  inside : ∀ b ∈ T, region (loc b) (H*2^N) ⊆ Z
  rightOn : ∀ y ∈ Z, loc (P y) = y
  clock : ∀ y ∈ Z, enlarged K N x y → q (P y) = 1
  upper : ∀ i ∈ T, ∀ j ∈ T, response g q i j ≤ 2 * spinTwoPoint (XY.freeState β) (loc j-loc i)
  supports : Comparison g q P β Z

variable {g q loc P T β Z x} {A : Form} {α K d p : ℝ}
    {N H n B : ℕ} {z : ℕ × ℕ} {L : List (ℕ × ℕ)}

theorem partition (m : ℕ) (a : I) (V : I → List I → ℝ≥0∞) :
    (∑ y ∈ T.image (fun i => tile m (loc i)),
      row g q a (T.filter fun i => tile m (loc i) = y) V) = row g q a T V :=
  Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image.mpr ⟨i,hi,rfl⟩) _

theorem Intact.apply_cell (h : Intact g q loc P T β Z x K H N) (hB : Collar B)
    (hK : (H:ℝ)+1 ≤ K) (hd : 0 < d) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hf : p ≤ fraction d (72*slidingConstant) n) (hA : ‖A‖ ≤ 1)
    (hn : z.1 ≤ N) (hw : Remote.Wide β d H (2^z.1))
    (hr : ∃ r, Room α K (2^z.1) z.2 B n r)
    (b : I) (hb : b ∈ T) (j : I) (u : I → ℝ) (hu : 0 ≤ u) (huq : u ≤ q)
    (hu' : ∀ i, child loc K z.1 b i → u i = q i) :
    let C := cell loc T z.1 (loc b)
    row g u j C (skip loc K A α z) ≤ ENNReal.ofReal (1-p) * row g u j C (fun _ _ => 1) := by
  intro C
  obtain ⟨r,hR⟩ := hr
  have h₀ : region (loc b) (H*2^z.1) ⊆ Z := (region_mono _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide : 0 < 2) hn))).trans (h.inside _ hb)
  have h₁ (y) (hy : y ∈ region (loc b) (H*2^z.1)) : u (P y) = 1 := by
    have hg := centered hy hK
    have h' : child loc K z.1 b (P y) := by rw [child,h.rightOn _ (h₀ hy)]; exact hg
    rw [hu' _ h']
    exact h.clock _ (h₀ hy) ((enlarged_congr ((h.exact b).mp hb)).mp
      (enlarged_nested hR.amp hn hg))
  have h₂ : C ⊆ T := Finset.filter_subset ..
  have h₃ := h.toWhole.part hn hb
  refine h₃.skip_le hp hp' hu ?_
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hf
    (show 0 ≤ total g u j C from Finset.sum_nonneg fun _ _ => response_nonneg ..))).trans ?_
  exact h₃.chart.event_le hB hd (one_le_pow₀ one_le_two) hR hw hu h₁
    (fun i hi k hk => (response_mono _ huq _ _).trans (h.upper i (h₂ hi) k (h₂ hk)))
    (h.supports.restrict h₀ huq) hA j


def separated (L : List (ℕ × ℕ)) : Prop :=
  L.Pairwise (fun u v => u.1 ≤ v.2)

theorem Intact.repeat_bound (h : Intact g q loc P T β Z x K H N)
    (hB : Collar B) (hK : (H:ℝ)+1 ≤ K) (hK' : 2 ≤ K) (hd : 0 < d)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hf : p ≤ fraction d (72*slidingConstant) n)
    (hA : ‖A‖ ≤ 1) (a : I) (hL : separated L)
    (hs : ∀ z ∈ L, z.2 ≤ z.1 ∧ z.1 ≤ N ∧ Remote.Wide β d H (2^z.1) ∧
      ∃ r, Room α K (2^z.1) z.2 B n r) :
    row g q a T (miss loc K A α L) ≤
      ENNReal.ofReal (1-p)^L.length * row g q a T (fun _ _ => 1) := by
  induction L with
  | nil => simp [show miss loc K A α [] = fun _ _ => 1 by funext i w; simp [miss]]
  | cons z L ih =>
    obtain ⟨hz,hn,hw,hr⟩ := hs z List.mem_cons_self
    obtain ⟨h₀,h₁⟩ := List.pairwise_cons.mp hL
    have h₂ := List.forall_mem_cons.mp hs |>.2
    rw [List.length_cons,pow_succ',mul_assoc]
    refine le_trans ?_ (mul_le_mul_right (ih h₁ h₂) _)
    rw [← partition (loc := loc) z.1 _ (miss loc K A α (z::L)),
      ← partition (loc := loc) z.1 _ (miss loc K A α L),Finset.mul_sum]
    refine Finset.sum_le_sum fun y hy => ?_
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    exact conditional h.nonnegative hK' hz
      (fun t ht => ⟨h₀ t ht,(h₂ t ht).1⟩) a b (fun _ hi => (Finset.mem_filter.mp hi).2)
      (h.apply_cell hB hK hd hp hp' hf hA hn hw hr b hb)


open NonGaussian.Height.Wave (Space Coeff phi Variation)
open NonGaussian.Height (center screen)
open NonGaussian.Budget (Segment)
open NonGaussian.Bridge.Trial (keepChance)
open NonGaussian.Height.Normal (law raw cube raw_cube_finite raw_cube_pos Pair)
open MeasureTheory

def chance (loc : I → Site) (K A θ r : ℝ) (s : Segment) (F : Space → ℝ) (b : I) :=
  keepChance r (fun w => law {c | screen loc K A s (F ∘ phi c θ (2^s.v))
    ‖fderiv ℝ F (center s.v (loc b))‖ (loc b) w})

def probability : ℝ :=
  min 1 (((raw cube)⁻¹ * raw (Metric.ball (0:Pair) (1/10000:ℝ))).toReal)

theorem probability_le : probability ≤ 1 := min_le_left ..

theorem probability_pos : 0 < probability := by
  have hv : raw (Metric.ball (0:Pair) (1/10000:ℝ)) ≠ ∞ := measure_ball_lt_top.ne
  have hp := Metric.measure_ball_pos raw (0:Pair) (by norm_num : 0 < (1/10000:ℝ))
  exact lt_min one_pos (ENNReal.toReal_pos
    (ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr raw_cube_finite) hp.ne').ne'
    (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr raw_cube_pos.ne') hv))

def discount : ℝ := 1 - probability / 4
theorem discount_pos : 0 < discount := by unfold discount; linarith only [probability_le]
theorem discount_lt : discount < 1 := by unfold discount; linarith only [probability_pos]

structure Window (c : ℝ) (H : ℕ) (K A θ : ℝ) (m l : ℕ) : Prop where
  apply : ∀ {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {g : NonGaussian.Bridge.Graph I E} {q : I → ℝ}
    {loc : I → Site} {P : Site → I} {T : Finset I} {β : Band} {Z : Finset Site} {x : Site}
    {s : Segment} {F : Space → ℝ} {r : ℝ} {L : List (ℕ × ℕ)},
    Intact g q loc P T β Z x K H s.v → Variation F s.v (θ/10000) →
    r ∈ Set.Icc (0:ℝ) (1/2) → separated L → m ≤ L.length →
    (∀ z ∈ L, s.u ≤ z.2 ∧ z.2+l ≤ z.1 ∧ z.1 ≤ s.v ∧ Remote.Inner β c (2^z.1)) →
    ∀ a : I, row g q a T (chance loc K A θ r s F) ≤
      ENNReal.ofReal discount * row g q a T (fun _ _ => 1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Displace
end
