module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Chosen.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Chosen.Small

/-! A radius-dependent set is read first at the random mark and then at the
end of the bridge. Only the latter reading is used to test its volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Chosen

open MeasureTheory Filter NonGaussian Threshold Bridge Bridge.Chain
open Long.Cone Long.Cone.Calm
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
open Scaling.Record.Contact (Annulus)
open Scaling.Record
open scoped ENNReal Classical

open Bridge.Chain.Marks (lag measurable_lag)

variable {N j : ℕ} {V : Annulus} {B : (↥(box N) → ℝ) → Set ↥(box N)}

def whole (ν : Law) (j N : ℕ) (X : Reading ↥(box N)) :=
  ENNReal.ofReal (Contact.unit ν j) * final (graph N) (ends j) [] (ends j) X 1

def extent (V : Annulus) := (2*((V.C:ℝ)+2)+1)^3

theorem extent_pos (V : Annulus) : 0 < extent V := by unfold extent; positivity

theorem volume_count (j : ℕ) (B : (↥(box N) → ℝ) → Set ↥(box N)) (s : ↥(box N) → ℝ) :
    volume j (B s) = (count B s : ℝ≥0∞) / ENNReal.ofReal (((2:ℝ)^j)^3) := by
  have hc : (B s).ncard = count B s := by
    rw [Set.ncard_eq_toFinset_card',count]
    congr 1
    ext
    simp
  rw [volume,hc]

theorem volume_measurable (hB : Seen B) (j : ℕ) :
    Measurable fun s => volume j (B s) := by
  simp only [volume_count]
  have hh : Measurable (fun s => (count B s : ℝ≥0∞)) := by
    simpa only [ENNReal.ofReal_natCast] using (measurable_count hB).ennreal_ofReal
  exact hh.div_const _

theorem volume_bound (hs : ∀ s, ∀ x ∈ B s, x.val ∈ Contact.region V j) (s : ↥(box N) → ℝ) :
    volume j (B s) ≤ ENNReal.ofReal (extent V) := by
  have hc : count B s ≤ (Contact.region V j).card :=
    Finset.card_le_card_of_injOn Subtype.val (fun y hy => hs s y (Finset.mem_filter.mp hy).2)
      (fun _ _ _ _ he => Subtype.ext he)
  have ht : (count B s:ℝ) ≤ extent V * ((2:ℝ)^j)^3 := by
    refine (Nat.cast_le.mpr hc).trans ?_
    simpa only [extent,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Contact.region] using
      Contact.cube_upper (V.C+2) (t := 2^j) (one_le_pow₀ one_le_two)
  rw [volume_count,ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    ENNReal.ofReal_ne_top,← ENNReal.ofReal_mul (extent_pos _).le,
    ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal ht

theorem volume_anti (hm : Antitone B) (j : ℕ) : Antitone (fun s => volume j (B s)) := by
  intro s r h
  exact ENNReal.div_le_div_right (Nat.cast_le.mpr (Set.ncard_le_ncard (hm h))) _

theorem average_whole (ν : Law) (V : Annulus) (j : ℕ) (hB : Seen B) (hm : Antitone B) :
    average ν V j N B ≤ whole ν j N
      (fun s => lag (tile V j N) 1 s * volume j (B s)) := by
  have hq : (0 : ↥(box N) → ℝ) ≤ 1 := zero_le_one
  apply mul_le_mul_right
  refine (mass_final (graph N) hq (fun _ _ _ h _ => volume_anti hm j h)).trans ?_
  simpa only [tally,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] using
    final_order (graph N) (σ := ends j) (τ := ends j) hq [tile V j N] (volume_measurable hB j)

theorem product_bound {x y R θ : ℝ≥0∞} (hθ : θ ≠ 0) (ht : θ ≠ ⊤) (hr : x ≤ R) :
    y * x ≤ θ * (y * y) + (R / θ) * x := by
  rcases le_or_gt x (θ * y) with h|h
  · exact le_add_right ((mul_le_mul_right h y).trans_eq (mul_left_comm ..))
  · have hy : y ≤ R/θ := (ENNReal.le_div_iff_mul_le (.inl hθ) (.inl ht)).mpr
      ((mul_comm ..).le.trans (h.le.trans hr))
    exact le_add_left (mul_le_mul_left hy _)

theorem weighted_bound {ν : Law} {Y X : Reading ↥(box N)} {R θ : ℝ≥0∞}
    (hY : Measurable Y) (hX : Measurable X) (hR : ∀ s, X s ≤ R)
    (hθ : θ ≠ 0) (ht : θ ≠ ⊤) :
    whole ν j N (fun s => Y s * X s) ≤
      θ * whole ν j N (fun s => Y s * Y s) + (R / θ) * whole ν j N X := by
  have hq : (0 : ↥(box N) → ℝ) ≤ 1 := zero_le_one
  unfold whole
  refine (mul_le_mul_right (final_mono (graph N) hq
    (fun s _ _ => product_bound (y := Y s) hθ ht (hR s))) _).trans_eq ?_
  have hy : Measurable fun s => Y s * Y s := hY.mul hY
  rw [final_add _ (hy.const_mul _),final_scale _ hy,final_scale _ hX]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Chosen
