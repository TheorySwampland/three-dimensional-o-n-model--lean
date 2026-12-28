module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Screen.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Screen.Graph
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Surface
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Removal.Short

/-! One table for the actual ordinary endpoints. The graph can
be a free volume, an identified volume or a periodic volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Screen

open Critical
open NonGaussian.Budget (Admissible Segment)
open NonGaussian.Height (tile_mono)
open Current.Twist.Row.Jump (mean full)
open Current.Twist.Row.Displace (Window Context discount discount_pos separated)
open Current.Twist.Row.Surface (Layout part part_box part_congr Face chart events)
open Current.Twist.Row.Surface.Short (strength)
open Weak (ghost erase)
open scoped ENNReal Classical

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {G : NonGaussian.Bridge.Graph I E} {S : Finset I} {p : I → Site} {P : Site → I}
    {q : I → ℝ} {x : I} {β : Band} {h c η A v : ℝ} {hh : 0 ≤ h}
    {H M k₀ k B N s t l d L m w : ℕ} {J : List Segment} {X : ℕ → ℝ}

local notation "step" => Current.Twist.Row.Surface.Short.small

/-- The chart price uses the original physical clocks. The field
clock is set to zero exactly on the expense side of the comparison. -/
theorem charge (hl : 4 ≤ l) (hH : 12 ≤ H) (hA : 7 ≤ A) (ht : 1 ≤ t) (hs : 6*t ≤ s)
    (hL : 1 ≤ L) (hfit : (L+3)*t ≤ 2^d) (hd : ∀ e ∈ J, d ≤ e.u)
    (hz : (H+5) * 2^N ≤ s)
    (hJ : Admissible X η k₀ k B N J) (hM : 1000 ≤ M)
    (hk : M+20 ≤ k₀) (hshort : ∀ e ∈ J, e.long = false)
    (hlay : Layout (step M) M k N s t J)
    (hw : Window c H ((H:ℝ)+1) A (strength M) m w)
    (htrial : ∀ b ∈ J, ∃ D : List (ℕ × ℕ), separated D ∧ m ≤ D.length ∧
      ∀ z ∈ D, b.u ≤ z.2 ∧ z.2+w ≤ z.1 ∧ z.1 ≤ b.v ∧ Inner β c (2^z.1))
    (hc : Context G q p P β (box (l*s))) (hfull : full G q P β s)
    (hx : p x ∉ box (l*s))
    (hj : ∀ i j, G.jump i j ≠ 0 → p j ∈ box (2*s) → ‖p i-p j‖ = 1)
    (hv : 0 ≤ v) (hY : 0 < ((box (3*s)).card:ℝ) * mean G q P (box (3*s)) x) :
    ∃ a : Plan p s t L,
      a.Supply (ghost G S hh) (Source.table q v) x
        (ENNReal.ofReal ((s:ℝ)/t * (t:ℝ)^3 / (64 * Current.Twist.Row.Surface.factor (step M) M J))) ∧
      a.expense (ghost G S hh) (Source.table q v) x P ≤
        ENNReal.ofReal (2*6*discount^J.length * ((box (3*s)).card * mean G q P (box (3*s)) x)) := by
  let loc (i : Option I) := i.elim (p x) p
  let K := (H:ℝ)+1
  let W := ghost G S hh
  let Q := Source.table q v
  let Y := (box (3*s)).card * mean G q P (box (3*s)) x
  let T (b : Face) := NonGaussian.Height.weight (1/2) J
    (events (chart s b) loc K A (step M) M k J)
  have hb := Nat.mul_le_mul_right s hl
  have hK : 8 ≤ K := by
    have h₀ : (12:ℝ) ≤ H := by exact_mod_cast hH
    unfold K
    linarith only [h₀]
  have hy (i : Site) (hi : i ∈ box (3*s)) : p (P i) = i :=
    hc.rightOn i (Cut.box_subset (by omega : 3*s ≤ l*s) hi)
  have he (i : I) : loc (some i) = p i := rfl
  have h₀ (b : Face) : NonGaussian.Height.total NonGaussian.Height.Experiment.law (ends P s (part s N b))
      (NonGaussian.Bridge.ordinary W (erase*Q) (some x)) (T b) ≤
      ENNReal.ofReal (discount^J.length) * ENNReal.ofReal Y := by
    let D := (box (3*s)).filter (· ∈ part s N b)
    have hb₀ : D ⊆ box (3*s) := Finset.filter_subset ..
    have hb₁ : D ⊆ box (l*s) := hb₀.trans (Cut.box_subset (by omega))
    have hr (e : Segment) (he : e ∈ J) : (H+5) * 2^e.v ≤ s :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2)
        (hJ.bounded e he))).trans hz
    refine Current.Twist.Row.Removal.Short.erased (S := S) (hh := hh) (r := 1/2)
      (loc' := loc) hc hb₁ hb₀ he hx ?_ ?_
      (fun i hi j hj => hfull i (hb₀ hi) j (hb₀ hj)) ?_ hJ
      (hlay.variation b) hk hlay.positive hM hshort le_rfl hK hv hw htrial
    · intro e he y hy v heq
      have hm : v ∈ part s N b :=
        (part_congr (tile_mono (hJ.bounded e he) heq)).mpr ((Finset.mem_filter.mp hy).2)
      exact Finset.mem_filter.mpr ⟨Cut.box_subset (by omega : 2*s ≤ 3*s) (part_box hm),hm⟩
    · intro e he y hy
      exact room hl ((Nat.mul_le_mul_right _ (by omega : H ≤ H+5)).trans (hr e he)) y (hb₀ hy)
    · intro e he y hy
      exact outside hl (hr e he) y (hb₀ hy) hx
  rw [mul_assoc (2*6:ℝ)]
  refine hlay.payment (μ := NonGaussian.Height.Experiment.law) (a := 1/2) (loc := loc) (K := K)
    hA (by linarith only [hK]) ht hL hs hfit hd he hy
    (fun h => hx (Cut.box_subset (by omega : 2*s ≤ l*s) h)) hj
    (mul_pos (pow_pos discount_pos _) hY) (fun b => ?_)
  rw [ENNReal.ofReal_mul (pow_pos discount_pos _).le]
  exact h₀ b

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Screen
end
