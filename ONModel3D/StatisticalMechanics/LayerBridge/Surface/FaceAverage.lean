module

public import ONModel3D.StatisticalMechanics.LayerBridge.Face
import all ONModel3D.StatisticalMechanics.LayerChain.Root
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Tangential translation of the uniform average on a square face,
os/vector/surface.md, lines 42–52. The summand may vary with the scale. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface

open Filter LayerChain PhaseDiagram.Pressure
open scoped Topology

theorem tendsto_face_collar (k : Fin 3) (b : ℕ) :
    Tendsto (fun L => (((face k (L+b)).card : ℝ) - (face k L).card) / (face k L).card)
      atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 2*n+1; omega) tendsto_id
  have h := (tendsto_const_div_atTop_nhds_zero_nat (2 * (b : ℝ))).comp ht
  have hs := ((h.const_add 1).pow 2).sub_const 1
  simp only [Function.comp_apply, add_zero, one_pow, sub_self] at hs
  refine hs.congr' (Eventually.of_forall fun n => ?_)
  have hn : 0 < ((face k n).card : ℝ) := by rw [face_card]; positivity
  dsimp only
  rw [sub_div, div_self hn.ne', face_card, face_card, Nat.cast_pow, Nat.cast_pow, ← div_pow]
  push_cast
  congr 2
  field_simp
  ring

theorem move_face_subset {a : Site} {k : Fin 3} {b : ℕ} (ha : a ∈ face k b) (L : ℕ) :
    move a (face k L) ⊆ face k (L+b) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
  obtain ⟨ha, hka⟩ := Finset.mem_filter.mp ha
  obtain ⟨hx, hkx⟩ := Finset.mem_filter.mp hx
  change a + x ∈ face k (L+b)
  refine Finset.mem_filter.mpr ⟨(box_mem_iff _ _).mpr fun i => ?_, by simp [hka, hkx]⟩
  have := (box_mem_iff _ _).mp ha i
  have := (box_mem_iff _ _).mp hx i
  rw [Pi.add_apply]
  omega

theorem tendsto_face_difference {a : Site} {k : Fin 3} (ha : a k = 0)
    {f : ℕ → Site → ℝ} {C : ℝ} (hf : ∀ n x, |f n x| ≤ C) :
    Tendsto (fun n => ((∑ x ∈ face k n, f n (a+x)) - ∑ x ∈ face k n, f n x) /
      ((face k n).card : ℝ)) atTop (𝓝 0) := by
  obtain ⟨b, hb⟩ := (eventually_subset_box {a}).exists
  have ha' : a ∈ face k b := Finset.mem_filter.mpr ⟨hb (Finset.mem_singleton_self a), ha⟩
  have ht := (tendsto_face_collar k b).mul_const (C+C)
  rw [zero_mul] at ht
  refine squeeze_zero_norm (fun n => ?_) ht
  have hm := LayerChain.sum_error (move_face_subset ha' n) (hf n)
  have hi := LayerChain.sum_error (face_mono k (Nat.le_add_right n b)) (hf n)
  rw [move, Finset.sum_map, Finset.card_map, abs_sub_comm] at hm
  rw [norm_div, Real.norm_natCast, Real.norm_eq_abs, div_mul_eq_mul_div, mul_add]
  exact div_le_div_of_nonneg_right ((abs_sub_le _ _ _).trans (add_le_add hm hi))
    (Nat.cast_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface
