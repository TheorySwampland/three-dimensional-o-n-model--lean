module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Local.Wide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Tile
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Scale

/-! Physical estimates on the double tile. They apply after any
exterior identification and any change of clocks outside the
intact region. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote

open StatisticalMechanics.PhaseDiagram Critical
open Arrival (cube place)
open NonGaussian.Bridge (freeGraph response)
open Current.Twist.Row.Jump (tile tile_card tile_size mem_tile)
open Current.Twist.Row.Label.Diagonal (Local Spread)
open Weak (level level_sq)

variable {I : Type} [Fintype I] {β : Band} {d K b : ℝ} {N L t : ℕ} {w z x y : Site}
    {π : ↥(box N) → I} {q : I → ℝ} {D : Finset Site}

omit [Fintype I] in
theorem tile_point (hL : 12 ≤ L) (hc : Linear.Clear (q ∘ π) (w+z) (L*t))
    (hx : x ∈ tile (2*t) z) :
    (place N w x).val = w+x ∧ cube (w+z) (3*(2*t)) (place N w x) ∧
      q (π (place N w x)) = 1 := by
  have hm := mem_tile.mp hx
  have hs : 3*(2*t) ≤ L*t := by have := Nat.mul_le_mul_right t hL; omega
  have hi := Cut.box_subset hs hm
  have hh := hc.room _ hi
  rw [show w+z+(x-z) = w+x by abel] at hh
  have he : (place N w x).val = w+x := by rw [place,dite_eq_left hh]
  refine ⟨he,?_,hc.intact _ ?_⟩
  · rw [cube,he,add_sub_add_left_eq_sub]
    exact hm
  · rw [cube,he,add_sub_add_left_eq_sub]
    exact hi

theorem Wide.pair (h : Wide β d L t) (hc : Linear.Clear (q ∘ π) (w+z) (L*t))
    (hx : x ∈ tile (2*t) z) (hy : y ∈ tile (2*t) z) :
    d * level β t ^ 2 ≤
      response (Ring.identify (freeGraph (in_band β.property).1.le (box N)) π) q
        (π (place N w x)) (π (place N w y)) := by
  obtain ⟨h₁,h₂,_⟩ := tile_point h.size hc hx
  obtain ⟨h₃,h₄,_⟩ := tile_point h.size hc hy
  have hs : 6*(2*t) ≤ L*t := by have := Nat.mul_le_mul_right t h.size; omega
  have hu := Interior.residual (in_band β.property) hc _ _ h₂ h₄ hs
  rw [h₁,h₃,add_sub_add_left_eq_sub] at hu
  have hd := sub_mem_double_box (mem_tile.mp hy) (mem_tile.mp hx)
  rw [sub_sub_sub_cancel_right,show 2*(3*(2*t)) = 12*t by ring] at hd
  refine le_trans ?_ (Weak.Lower.contracted _ π q _ _)
  linarith only [hu,h.lower _ hd,h.drop]

theorem row_cost (β : Band) (ht : 1 ≤ t) (hD : (t:ℝ)^3 ≤ D.card)
    (hd : 0 < d) (hK : 2744 ≤ K) (hk : 288 * slidingConstant ≤ K*d) (z : Site) :
    ((tile (2*t) z).card:ℝ) ≤ K * D.card ∧
      2 * X β (12*t) ≤ K * (D.card:ℝ) * (d * level β t ^ 2) := by
  have hp : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have hb := in_band β.property
  have hx := positive hb t
  have h₀ : 0 ≤ K := by linarith only [hK]
  constructor
  · rw [tile_card]
    have hs := (tile_size (by omega : 1 ≤ 2*t)).2
    push_cast at hs
    exact (hs.trans_eq (show 343 * (2 * (t:ℝ)) ^ 3 = 2744 * (t:ℝ)^3 by ring)).trans
      (mul_le_mul hK hD (by positivity) h₀)
  · have he := Current.Twist.Row.Jump.scale hb ht (by decide : 1 ≤ 12)
    rw [level_sq hb]
    refine (mul_le_mul_of_nonneg_left he zero_le_two).trans ?_
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right
      (mul_le_mul hk hD (by positivity) (mul_nonneg h₀ hd.le))
      (show 0 ≤ X β t / (t:ℝ)^3 by positivity)).trans_eq (by ring))
    push_cast
    field_simp
    ring

theorem Wide.physical [DecidableEq I] (h : Wide β d L t) (hd : 0 < d) (hb : 0 < b)
    (ht : 1 ≤ t) (hD : (t:ℝ)^3 ≤ D.card) (hs : D ⊆ tile t z)
    (hK : 2744 ≤ K) (hk : 288 * slidingConstant ≤ K*d)
    (hc : Linear.Clear (q ∘ π) (w+z) (L*t)) :
    let G := Ring.identify (freeGraph (in_band β.property).1.le (box N)) π
    let P := π ∘ place N w
    let T := tile (2*t) z
    Set.InjOn P T →
    (∀ u ∈ T, ∀ v ∈ T, response G q (P u) (P v) ≤
      2 * spinTwoPoint (XY.freeState β) (v-u)) →
    (∀ i ∈ D, ∃ V, Spread G q D P T K (d * level β t ^ 2) b i V) →
      Local G q D P T K (d * level β t ^ 2) b := by
  intro G P T hf hu hsp
  have hβ := in_band β.property
  have h₀ := Weak.level_pos hβ ht
  have hp : 0 < (D.card:ℝ) := (pow_pos (Nat.cast_pos.mpr ht) 3).trans_le hD
  obtain ⟨hsize,hr⟩ := row_cost β ht hD hd hK hk z
  refine ⟨by linarith only [hK],by positivity,hb,Finset.card_pos.mp (Nat.cast_pos.mp hp),?_,
    hsize,hf,fun _ hx => (tile_point h.size hc hx).2.2,
    fun _ hx _ hy => h.pair hc hx hy,?_,hsp⟩
  · intro i hi
    exact mem_tile.mpr (Cut.box_subset (by omega : 3*t ≤ 3*(2*t)) (mem_tile.mp (hs hi)))
  intro u hm
  refine le_trans ?_ hr
  change _ ≤ 2 * ∑ x ∈ box (12*t), spinTwoPoint (XY.freeState β) x
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum_of_injOn (fun v => v-u) (fun _ _ _ _ he => sub_left_inj.mp he)
    ?_ (hu u hm) (fun _ _ _ => mul_nonneg zero_le_two ((free_regular hβ).nonneg _))
  refine Finset.image_subset_iff.mpr fun v hv => ?_
  have hu' := sub_mem_double_box (mem_tile.mp hv) (mem_tile.mp hm)
  rwa [sub_sub_sub_cancel_right,show 2*(3*(2*t)) = 12*t by ring] at hu'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote
