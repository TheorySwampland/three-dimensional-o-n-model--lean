module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Removal.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Removal.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Surface.Short
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Displace.Supply

/-! The short-screen expense on a chart of a genuine erased graph.
The trial windows lie inside their selected segment. Its width has
no effect on the size of the single fresh wave. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Removal.Short

open NonGaussian Budget Height.Wave
open NonGaussian.Height (reserve reserve_of_length enlarged tile)
open NonGaussian.Height.Experiment (law cell parent)
open NonGaussian.Bridge (ordinary response Entered)
open NonGaussian.Bridge.Prediction (region)
open Scaling.Thermal Scaling.Thermal.Length StatisticalMechanics.PhaseDiagram
open Weak (ghost erase erase_nonneg)
open Surface.Short (strength small)
open Displace (Window Context discount Intact separated)
open scoped ENNReal

variable {X : ℕ → ℝ} {η K A r c : ℝ} {k₀ k J N M m l H i : ℕ}
    {b : Segment} {L : List Segment} {F : Space → ℝ}
    {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {g : Bridge.Graph I E} {q : I → ℝ} {x : I}
    {loc : I → Site} {P : Site → I} {T : Finset I} {Z Y : Finset Site} {β : Band}

theorem half (hr : 1/2 ≤ r) (hk₀ : 2 ≤ k₀) (hs : b.u + k₀ = b.v) :
    reserve r b ≤ 1/2 := by
  rw [reserve_of_length hs,one_div,← Real.rpow_neg_one]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hp : (2:ℝ) ≤ k₀ := by exact_mod_cast hk₀
  linarith only [mul_le_mul hr hp (by norm_num : (0:ℝ) ≤ 2) (by linarith : 0 ≤ r)]

theorem step (hL : Admissible X η k₀ k J N L) (hF : Variation F N (48 * small M))
    (hk₀ : M+20 ≤ k₀) (hk : 0 < k) (hM : 1000 ≤ M) (hl : ∀ b ∈ L, b.long = false)
    (hr : 1/2 ≤ r) (hK : 8 ≤ K) (hq : 0 ≤ q)
    (hw : Window c H K A (strength M) m l)
    (hi : i < L.length)
    (ha : ∀ y ∈ T, ¬parent loc K L[i] y x)
    (hp : ∀ y ∈ T, ∀ j u, Entered g q (parent loc K L[i] y) j u →
      Intact g u loc P (cell loc L[i] T y) β Z (loc y) K H L[i].v)
    (ht : ∃ D : List (ℕ × ℕ), separated D ∧ m ≤ D.length ∧
      ∀ z ∈ D, L[i].u ≤ z.2 ∧ z.2+l ≤ z.1 ∧ z.1 ≤ L[i].v ∧ Remote.Inner β c (2^z.1)) :
    let B := Height.mass law T (ordinary g q x) r L (Surface.events F loc K A (small M) M k L)
    B (i+1) ≤ ENNReal.ofReal discount * B i := by
  have he := List.getElem_mem hi
  have hv := hL.valid L[i] he
  rw [Segment.Valid,hl L[i] he] at hv
  exact at_index hL (by omega) hk hi (hl L[i] he) hF.diff.continuous
    (by linarith only [hr]) hK hq (Surface.Short.before hL hF hk₀ hk hM hl L[i] he)
    (half hr (by omega : 2 ≤ k₀) hv.1) ha hw hp ht

variable {S : Finset I} {h v : ℝ} {hh : 0 ≤ h}
    {loc' : Option I → Site} {s : ℕ}

/-- One chart, with all initial radii and graph edges kept fixed.
The field clock vanishes only on the ordinary side of the estimate. -/
theorem erased (hctx : Context g q loc P β Z) (hY : Y ⊆ Z) (hbox : Y ⊆ box (3*s))
    (he : ∀ i, loc' (some i) = loc i) (ho : loc' none ∉ Z)
    (hu : ∀ b ∈ L, ∀ y ∈ Y, ∀ v, tile b.v v = tile b.v y → v ∈ Y)
    (hz : ∀ b ∈ L, ∀ y ∈ Y, region y (H*2^b.v) ⊆ Z)
    (hp : ∀ i ∈ Y, ∀ j ∈ Y, response g q (P i) (P j) ≤ 2*spinTwoPoint (XY.freeState β) (j-i))
    (hx : ∀ b ∈ L, ∀ y ∈ Y, ¬enlarged K b.v y (loc x))
    (hL : Admissible X η k₀ k J N L) (hF : Variation F N (48 * small M))
    (hk₀ : M+20 ≤ k₀) (hk : 0 < k) (hM : 1000 ≤ M) (hl : ∀ b ∈ L, b.long = false)
    (hr : 1/2 ≤ r) (hK : 8 ≤ K) (hv : 0 ≤ v)
    (hw : Window c H K A (strength M) m l)
    (ht : ∀ b ∈ L, ∃ D : List (ℕ × ℕ), separated D ∧ m ≤ D.length ∧
      ∀ z ∈ D, b.u ≤ z.2 ∧ z.2+l ≤ z.1 ∧ z.1 ≤ b.v ∧ Remote.Inner β c (2^z.1)) :
    Height.total law (Y.image (some ∘ P)) (ordinary (ghost g S hh) (erase*Source.table q v) (some x))
      (Height.weight r L (Surface.events F loc' K A (small M) M k L)) ≤
      ENNReal.ofReal (discount^L.length) *
        ENNReal.ofReal ((box (3*s)).card * Jump.mean g q P (box (3*s)) x) := by
  have hq := Source.table_nonneg hctx.nonnegative hv
  refine price g P hq hbox Displace.discount_pos.le ?_
  intro i hi
  have hb := List.getElem_mem hi
  refine step (P := some ∘ P) (Z := Z) (β := β) hL hF hk₀ hk hM hl hr hK
    (mul_nonneg erase_nonneg hq) hw hi ?_ ?_ (ht _ hb)
  · intro y hy
    obtain ⟨z,hz',rfl⟩ := Finset.mem_image.mp hy
    rw [parent,Function.comp_apply,he,he,hctx.rightOn _ (hY hz')]
    exact hx _ hb _ hz'
  intro y hy j u hj
  exact hctx.erased_intact he ho hY (hu _ hb) (hz _ hb) hp hy hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Removal.Short
