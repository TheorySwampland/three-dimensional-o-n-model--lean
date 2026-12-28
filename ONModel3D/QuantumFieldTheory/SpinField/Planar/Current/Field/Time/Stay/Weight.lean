module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Stay.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Weight

/-! One site weight records the load of all tiles selected on
the same prefix. The overlap and the total mass bounds do not
depend on the values of the radial coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Stay

open Twist.Row.Jump
open Scaling.Thermal.Length.Weak
open Scaling.Thermal.Length.Weak.Choose
open Twist.Row.Label (clock)
open scoped ENNReal Classical

variable {s t n L : ℕ} {Z : Finset Site}

def share (s t : ℕ) (Z : Finset Site) : Site → ℝ :=
  load Z (tile t) (fun z => Choose.weight s z / normal s t)

theorem share_nonneg (hs : 1 ≤ s) (t : ℕ) (Z : Finset Site) (i : Site) :
    0 ≤ share s t Z i :=
  load_nonneg Z (tile t) (fun z => Choose.weight s z / normal s t)
    (fun z _ => div_nonneg (weight_nonneg s z) (normal_pos hs t).le) i

theorem share_le (hs : 1 ≤ s) (t : ℕ) (Z : Finset Site) (i : Site) :
    share s t Z i ≤ 1 :=
  tile_load (Z := Z) (U := tile t) (w := fun z => Choose.weight s z / normal s t)
    (fun _ _ => Finset.Subset.refl _) (fun z _ => charge_unit hs t z) i

variable {I : Type} (p : I → Site)

theorem share_bound (ht : 1 ≤ t) (hs : 7*t ≤ s) (hn : 1 ≤ n) (hL : 1 ≤ L)
    (hu : n*(8*t) ≤ s) (w : List (Option I)) :
    ∑ i ∈ box (3*s), share s t (admitted p s t n L w) i ≤
      343 * factor L * ((s:ℝ)/t) * (t:ℝ)^3 := by
  let Z := admitted p s t n L w
  let a := fun z => Choose.weight s z / normal s t
  have hi : 1 ≤ s := by omega
  have h₀ : Z ⊆ box (2*s) := Finset.filter_subset _ _
  have h₁ : ∀ z ∈ Z, 0 ≤ a z := fun z _ => div_nonneg (weight_nonneg _ _) (normal_pos hi t).le
  have h₂ : (∑ z ∈ Z, a z) ≤ factor L * ((s:ℝ)/t) := by
    unfold a
    rw [← Finset.sum_div,div_le_iff₀ (normal_pos hi t)]
    exact (admitted_le p hi hn hL t w).trans (overhead_le L ht (by omega) hu)
  refine (load_bound Z (tile t) a (A := box (3*s)) (fun z hz => tile_subset (by omega) (h₀ hz))
    h₁ (N := 343 * (t:ℝ)^3) (fun z _ => by rw [tile_card]; exact (tile_size ht).2)).trans ?_
  exact (mul_le_mul_of_nonneg_right h₂ (by positivity)).trans_eq (by ring)

variable (q : I → ℝ) (P : Site → I)

def time (t : ℕ) (z : Site) (r : I → ℝ) := ENNReal.ofReal (clock q (tile t z) P r)

theorem value_eq (hs : 1 ≤ s) (hz : Z ⊆ box (2*s)) {D : Finset Site}
    (hD : Weak.region s t ⊆ D) {r : I → ℝ} (hr : r ≤ q) :
    Scaling.Thermal.Length.Weak.Stop.value Z (Choose.weight s) (time q P t) r =
      ENNReal.ofReal (normal s t * measured D P (share s t Z) q r) := by
  let a := fun z => Choose.weight s z / normal s t
  have h₀ (z) (_ : z ∈ Z) : 0 ≤ Choose.weight s z * clock q (tile t z) P r :=
    mul_nonneg (weight_nonneg _ _) (clock_nonneg _ _ hr)
  have hu (z) (h : z ∈ Z) : tile t z ⊆ D := (Weak.covers (hz h)).trans hD
  unfold Scaling.Thermal.Length.Weak.Stop.value time
  simp_rw [← ENNReal.ofReal_mul (weight_nonneg _ _)]
  rw [← ENNReal.ofReal_sum_of_nonneg h₀,measured,share,
    ← load_sum Z (tile t) a hu (fun i => q (P i) - r (P i)),Finset.mul_sum]
  exact congrArg ENNReal.ofReal (Finset.sum_congr rfl fun z _ => by
    rw [← mul_assoc,show normal s t * a z = Choose.weight s z by
      unfold a
      exact mul_div_cancel₀ _ (normal_pos hs t).ne']
    rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Stay
end
