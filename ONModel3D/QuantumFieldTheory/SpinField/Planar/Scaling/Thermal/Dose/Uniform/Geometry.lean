module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Detector.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Comparison

/-! Two fixed aspect ratios pay for the wall covers and the
one-colour reset. In the inner window the outer auxiliary cut
also shrinks. This keeps the cost independent of the separation
between the two windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Uniform

open Filter MeasureTheory Exclusion
open Wall (Geometry nearScale farScale active scale vacuum)
open Delete (observe Cover)
open Delete.Single (depth)
open Thermal.Ring (inner)
open scoped Topology

variable {ι : Type} {l : Filter ι} {N : ι → ℕ} {P : ι → Wall.Pair}
    {d A C : ℝ} {B K n : ℕ}

private def cost (A d : ℝ) (B : ℕ) :=
  max (A * (2:ℝ)^d) (farScale B d * (A * ((↑(16 * B) : ℝ)^d)))

private theorem bound (h : SourceBounds l N P d A) (hB : 8 < B) (hK : 256 ≤ K) :
    ∀ᶠ i in l, Delete.Source.Bound (P i) B K (N i) d (cost A d B) := by
  let a := inner B K / (8 * B : ℝ)
  let c : ℝ := ↑(16 * B)
  have hi := Ring.inner_pos hB hK
  have ha : 0 < a := by unfold a; positivity
  have hc : 0 < c := by unfold c; positivity
  have ht : Tendsto (fun n : ℕ => (↑(16*B*n) : ℝ) / n) atTop (𝓝 c) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Nat.cast_mul,mul_div_cancel_right₀ _ (by positivity)]
  have hm := h.test (fun n => depth B K n true) a ha
    ((tendsto_nat_floor_mul_div_atTop ha.le).comp tendsto_natCast_atTop_atTop)
  have ho := h.test (fun n => depth B K n false) c hc ht
  have he : nearScale B K d * (A / a^d) = A * (2:ℝ)^d := by
    rw [nearScale,show inner B K / (4 * B : ℝ) = a * 2 by unfold a; ring,
      Real.mul_rpow ha.le zero_le_two]
    field_simp
  filter_upwards [hm,ho] with i hx hy
  refine ⟨hx.1,hy.2.1,?_,?_⟩
  · refine (mul_le_mul_of_nonneg_left hx.2.2.1
      (by unfold nearScale; positivity)).trans ?_
    rw [he]
    exact le_max_left ..
  · rw [← Delete.Source.second B K]
    exact (mul_le_mul_of_nonneg_left hy.2.2.2
      (by unfold farScale; positivity)).trans (le_max_right ..)

theorem cover (ht : Current.BoundedTwist) (A d : ℝ) (hB : 8 < B) :
    ∃ C : ℝ, ∀ {K : ℕ} {P : ι → Wall.Pair}, 256 ≤ K → SourceBounds l N P d A →
      Tendsto N l atTop → (∀ᶠ i in l, Geometry (P i) B K (N i)) →
      ∀ c > C, ∀ᶠ i in l, Cover (P i) B K (N i) d c := by
  obtain ⟨C,_,hc⟩ := Delete.Source.eventual ht (cost A d B)
  refine ⟨C,?_⟩
  intro K P hK h hn hg c hC
  have hb := bound h hB hK
  have h' := hc l N P (d := d) hn hg (fun m hm => hb.mono fun _ h =>
    ⟨h.near,h.far,h.inside.trans hm.le,h.outside.trans hm.le⟩)
  exact h'.mono fun _ hi => hi.increase hC.le

private def width (B : ℕ) := 128 * B * B

private theorem width_large (hB : 8 < B) : 64 ≤ width B :=
  (show 64 ≤ 128 by decide).trans ((Nat.le_mul_of_pos_right _ (by omega : 0 < B)).trans
    (Nat.le_mul_of_pos_right _ (by omega : 0 < B)))

private theorem contained (hB : 8 < B) (hK : 256 ≤ K) (e : Bool)
    (hr : 1 ≤ ⌊scale B K e / (32 * B : ℝ) * n⌋₊) :
    active B K n e ⊆ box (width B * ⌊scale B K e / (32 * B : ℝ) * n⌋₊) \
      box (8 * ⌊scale B K e / (32 * B : ℝ) * n⌋₊) := by
  let a := scale B K e / (32 * B : ℝ) * n
  let r := ⌊a⌋₊
  have h₀ : (1:ℝ) ≤ r := Nat.one_le_cast.mpr hr
  have hs : 0 < scale B K e := by
    cases e
    · exact Ring.inner_pos hB hK
    · exact zero_lt_one
  have h₁ : (r : ℝ) ≤ a := Nat.floor_le (by unfold a; positivity)
  have h₂ : a < 2 * r := by linarith only [h₀,Nat.lt_floor_add_one a]
  have h₃ : scale B K e * n / B = 32 * a := by unfold a; ring
  have h₄ : 4 * (B * scale B K e * n) = width B * a := by
    unfold a width
    push_cast
    field_simp
    ring
  have hW : (64:ℝ) ≤ width B := by exact_mod_cast width_large hB
  have hw := mul_le_mul hW h₀ (by norm_num) (Nat.cast_nonneg _)
  have hw' := mul_le_mul_of_nonneg_left h₂.le (Nat.cast_nonneg (α := ℝ) (width B))
  intro x hx
  obtain ⟨hl,hu⟩ := (Finset.mem_filter.mp hx).2
  rw [Finset.mem_sdiff,Critical.mem_box_norm,Critical.mem_box_norm,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_ofNat]
  change ‖x‖ ≤ (width B : ℝ) * r ∧ ¬ ‖x‖ ≤ 8 * (r : ℝ)
  exact ⟨by linarith only [hw,hw',h₄,hu],by linarith only [h₀,h₁,h₃,hl]⟩

/-- The reset comparison has the same constant at both endpoints and
at every prescribed separation K. -/
theorem reset (ht : Current.BoundedTwist) (d : ℝ) (hA : 0 < A) (hB : 8 < B) :
    ∃ C > (0 : ℝ), ∀ {K : ℕ} {P : ι → Wall.Pair}, 256 ≤ K → SourceBounds l N P d A →
      Tendsto N l atTop → (∀ᶠ i in l, Geometry (P i) B K (N i)) →
      ∀ e, ∀ᶠ i in l, ∀ D : Wall.Detector, ∀ k,
        (Detection.source (P i)).real (D.error Prod.fst
          ((observe (P i) B K (N i)).record e) (scale B K e) (N i) k) ≤
            C * vacuum.real (D.high (scale B K e) (N i)) := by
  have hW := width_large hB
  obtain ⟨C,hC,hbound⟩ := Detection.reset_bound ht
    (show 0 < A^2 * (width B : ℝ)^d by positivity)
  refine ⟨C,hC,?_⟩
  intro K P hK h hn hg e
  let a := scale B K e / (32 * B : ℝ)
  let r := fun n : ℕ => ⌊a * n⌋₊
  have he : 0 < scale B K e := by
    cases e
    · exact Ring.inner_pos hB hK
    · exact zero_lt_one
  have ha : 0 < a := by unfold a; positivity
  have hr : Tendsto (fun n => (r n : ℝ) / n) atTop (𝓝 a) :=
    (tendsto_nat_floor_mul_div_atTop ha.le).comp tendsto_natCast_atTop_atTop
  filter_upwards [hg,h.band hn ha hr (by omega : 4 ≤ width B)] with i hi hb
  exact hbound hi (Nat.mul_le_mul_right _ hW) (contained hB hK e hb.1.positive) hb.1 hb.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Uniform
end
