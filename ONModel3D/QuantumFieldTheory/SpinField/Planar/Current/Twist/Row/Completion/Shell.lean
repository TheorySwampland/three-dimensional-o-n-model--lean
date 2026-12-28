module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Completion.Payment
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Linear.Cover
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arrival.Support

/-! A shell about the terminal vertex separates the roots on the
torus. Each contributing word belongs to at least one full box
of translates of the small target. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Completion

open Filter NonGaussian StatisticalMechanics
open PhaseDiagram.Threshold (Side Cube)
open Scaling.Thermal.Length
open Bridge (ordinary response)
open Region (position place)
open Arrival (mark visit)
open Critical (mem_box_norm)
open scoped ENNReal Classical

variable {P : Side} {l s : ℕ} {y : Site}

def centers (l s : ℕ) (y : Site) := (box (l*s+5*s)).filter fun z =>
  0-z ∉ box (l*s) ∧ y-z ∉ box (l*s)

def target (o : Cube P) (s : ℕ) (z : Site) : Cube P → Prop :=
  fun i => i ∈ ball s (place o z)

theorem center (hs : 1 ≤ s) (hy : ‖y‖ = ↑(2*(l*s+4*s):ℕ)) {x v : Site}
    (hx : x ∈ box (l*s+4*s)) (hx' : (↑(l*s+4*s:ℕ):ℝ) < 1+‖x‖) (hv : v ∈ box s) :
    x-v ∈ centers l s y := by
  have hf : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hb := mem_box_norm.mp hx
  have hu := mem_box_norm.mp hv
  have h₀ := (norm_sub_le x v).trans (add_le_add hb hu)
  have h₁ := norm_le_norm_sub_add x v
  have h₂ := norm_le_norm_sub_add y (x-v)
  rw [centers,Finset.mem_filter,mem_box_norm,zero_sub,mem_box_norm,norm_neg,mem_box_norm]
  push_cast at h₀ hx' hy ⊢
  exact ⟨by linarith only [h₀],by linarith only [hx',hf,h₁,hu],
    by linarith only [hy,h₂,h₀,hf]⟩

variable {o : Cube P}

theorem shell (hs : 1 ≤ s) (hy : ‖y‖ = ↑(2*(l*s+4*s):ℕ))
    (hp : 2*(2*(l*s+4*s)) < P.val) (w : List (Cube P))
    (hw : ordinary (Region.graph P) 1 (place o y) o w ≠ 0) :
    ((box s).card:ℝ≥0∞) ≤ ∑ z ∈ centers l s y, mark (target o s z) w := by
  let R := l*s + 4*s
  have hy' : y ∈ box (2*R) := mem_box_norm.mpr hy.le
  have h₀ : position o o = 0 := by
    have hu := Region.position_place hp o (show (0:Site) ∈ box (2*R) by simp [mem_box_norm])
    simpa only [place,map_zero,zero_add] using hu
  have h₁ : position o (place o y) ∉ box R := by
    rw [Region.position_place hp o hy',mem_box_norm,hy,Nat.cast_mul,Nat.cast_two]
    change ¬2 * (R:ℝ) ≤ R
    have hR : (0:ℝ) < R := Nat.cast_pos.mpr (by dsimp [R]; omega)
    linarith only [hR]
  have hend : position o o ∈ box R := by simp [h₀,mem_box_norm]
  obtain ⟨u,j,v,rfl,hj,hu,_⟩ := (Bridge.ordinary_first _ 1 hw
    (hit := fun i => position o i ∈ box R) hend).split
  obtain ⟨i,hi,he⟩ := Bridge.ordinary_last_step (show place o y ≠ j from fun e => h₁ (by rw [e]; exact hj)) hw
  have ht : 2*(R+1) < P.val := by dsimp [R]; omega
  have hstep := Region.position_step ht o i j he hj
  have hfar := lt_of_not_ge (mt mem_box_norm.mpr (hu i hi))
  have h₃ := hfar.trans_le (norm_le_norm_sub_add (position o i) (position o j))
  rw [hstep] at h₃
  have hin (x : Site) (hx : x ∈ box s) : position o j - x ∈ centers l s y :=
    center hs hy hj h₃ hx
  rw [← mul_one (((box s).card):ℝ≥0∞),← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum_of_injOn (fun x => position o j-x)
    (fun _ _ _ _ h => sub_right_inj.mp h)
    (Finset.image_subset_iff.mpr hin) ?_ (fun _ _ _ => zero_le)
  intro x hx
  have hmem : target o s (position o j-x) j := by
    have hz := (Finset.mem_filter.mp (hin x hx)).1
    rw [target,Region.shifted_ball (by omega) hz,sub_sub_cancel]
    exact hx
  rw [mark,ite_eq_left (show ∃ i ∈ u ++ j :: v, target o s (position o j-x) i from
    ⟨j,by simp,hmem⟩)]

theorem covering (hs : 1 ≤ s) (hy : ‖y‖ = ↑(2*(l*s+4*s):ℕ))
    (hp : 2*(2*(l*s+4*s)) < P.val) (o : Cube P) :
    ((box s).card:ℝ) * response (Region.graph P) 1 (place o y) o ≤
      ∑ z ∈ centers l s y, (visit (Region.graph P) 1 (place o y) o (target o s z)).toReal := by
  have h : ((box s).card:ℝ≥0∞) * ENNReal.ofReal (response (Region.graph P) 1 (place o y) o) ≤
      ∑ z ∈ centers l s y, visit (Region.graph P) 1 (place o y) o (target o s z) := by
    rw [← Bridge.ordinary_total _ zero_le_one]
    unfold visit Bridge.tested
    rw [← ENNReal.tsum_mul_left,← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    refine tsum_le_tsum fun w => ?_
    rw [← Finset.sum_mul]
    by_cases hw : ordinary (Region.graph P) 1 (place o y) o w = 0
    · simp only [hw,mul_zero,le_refl]
    exact mul_le_mul_left (shell hs hy hp w hw) _
  have hv (z : Site) (_ : z ∈ centers l s y) :
      visit (Region.graph P) 1 (place o y) o (target o s z) ≠ ⊤ :=
    Arrival.visit_finite _ zero_le_one
  have he := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hv) h
  rwa [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_sum hv,
    ENNReal.toReal_ofReal (Bridge.response_nonneg ..)] at he

theorem window {u : ℝ} (hs : 1 ≤ s) (hy : ‖y‖ = ↑(2*(l*s+4*s):ℕ))
    (hp : 2*(2*(l*s+4*s)) < P.val) (o : Cube P)
    (hu : 0 ≤ u) (hl : ((l:ℝ)+5)^3 * u < response (Region.graph P) 1 (place o y) o) :
    ∃ z ∈ centers l s y, u < (visit (Region.graph P) 1 (place o y) o (target o s z)).toReal := by
  by_contra! hh
  have hv : ((centers l s y).card:ℝ) ≤ ((l:ℝ)+5)^3 * (box s).card := by
    have he := Linear.volume (r := s) (t := l*s+5*s) (by omega : 1 ≤ l+5)
      (by rw [Nat.add_mul])
    rw [Nat.cast_add,Nat.cast_ofNat] at he
    exact (Nat.cast_le.mpr (Finset.card_filter_le ..)).trans he
  have h0 : 0 < ((box s).card:ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0,by simp [mem_box_norm]⟩)
  have he := (covering hs hy hp o).trans (Finset.sum_le_card_nsmul _ _ u hh)
  rw [nsmul_eq_mul] at he
  exact (mul_lt_mul_of_pos_left hl h0).not_ge
    ((he.trans (mul_le_mul_of_nonneg_right hv hu)).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Completion
end
