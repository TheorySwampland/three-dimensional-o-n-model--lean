module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full.Balance

/-! Pass the inequality of single states to the limit. The scale is taken last, after all windows and centres are fixed. The tolerance for the mean deficit depends only on the error that is allowed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full

open MeasureTheory Filter
open Bridge Threshold State State.Arrival Long.Cone.Flow
open Bridge.Prediction (region mem_region Shrink mem_observedSites)
open Harmonic (Limit.Joint)
open Relative.Probe (frame)
open Height.Wave (Space)
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open scoped Topology
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η l J α ε : ℝ} {v : ℕ → ℕ} {M B n : ℕ}
  {𝒰 : Filter ℕ} {S : ℕ → Arrival} {h₀ k : Measure Space} {U : Space → ℝ}
  {ω κ ζ κ' κ'' φ : Space → ℝ} {T : Finset Site} {c : Site → Space} {g : Site → ℝ}

/-- The limits of the readings, with the measure h without marks. -/
def target (h₀ k : Measure Space) (U : Space → ℝ) : List (Space → ℝ) → (Space → ℝ) → ℝ
  | [], f => ∫ x, f x ∂h₀
  | L, f => (L.permutations.map fun m => ordered U k m f).sum

theorem target_cons (φ : Space → ℝ) (L : List (Space → ℝ)) (f : Space → ℝ) :
    target h₀ k U (φ :: L) f = ((φ :: L).permutations.map fun m => ordered U k m f).sum := rfl

theorem region_mono {o : Site} {R r : ℕ} (h : r ≤ R) : region o r ⊆ region o R := fun x hx => by
  rw [mem_region,box_mem_iff] at hx ⊢
  exact fun i => ⟨by have := (hx i).1; omega,by have := (hx i).2; omega⟩

theorem Ready.room (h : (S n).Ready M (v n)) (hB : Shrink ν B) (hM : B*16 ≤ M) :
    region (S n).o (8*2^(v n)) ⊆ (S n).box :=
  (region_mono (Nat.mul_le_mul_right _ (by have := hB.1; omega))).trans h.intact.inside

theorem state_volume (hv : Tendsto v atTop atTop) (hS : ∀ i, (S i).Ready M (v i)) (hB : Shrink ν B)
    (hM : B*16 ≤ M) (hφ : Window φ 8) :
    Tendsto (fun i => (∑ x : ↥(S i).box, φ (place (v i) (S i).o x.val)) / ((2:ℝ)^(v i))^3) atTop
      (𝓝 (∫ x, φ x)) := by
  refine (window_volume hv hφ (L := 8) (by norm_num)).congr fun i => ?_
  have h := window_sum (n := v i) hφ (L := 8) (by norm_num) (Ready.room (hS i) hB hM) fun _ => 1
  simp only [mul_one] at h
  rw [h]

theorem local_eventually (h : Limit.Joint ν η atTop v) (hS : ∀ i, (S i).Ready M (v i)) (hB : Shrink ν B)
    (hM : B*16 ≤ M) (hl : 1/2 ≤ l) (hφ : Window φ 8) (hp : 0 < ∫ x, φ x) :
    ∀ᶠ i in atTop, Local (S i) ν (v i) l φ := by
  have ha := ((amplitude_zero h.free).comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).comp h.grows
  filter_upwards [(state_volume h.grows hS hB hM hφ).eventually_const_lt (half_lt_self hp),
    ha.eventually_lt_const (show 0 < (∫ x, φ x)/4 by positivity)] with i h₁ h₂
  have hA := Qualification.amplitude_pos h.free (2^(v i))
  refine ⟨h.free,(hS i).intact.nonneg,(hS i).intact.upper,hl,hφ.nonneg,?_⟩
  have ht : 2 ≤ total (S i) ν (v i) φ := by
    rw [total,unit,← div_div,le_div_iff₀ hA]
    change Qualification.amplitude ν (2^(v i)) < _ at h₂
    linarith only [h₁,h₂]
  nlinarith only [ht,hl]

theorem shift_seven (hφ : Window φ 1) (hc : ∀ i ∈ T, ‖c i‖ ≤ 7) {i : Site} (hi : i ∈ T) :
    Window (shift (c i) φ) 8 := hφ.moved (hc i hi) (by norm_num)

theorem burden_panel {m : ℝ} {S : Arrival} {n : ℕ} (hω : Window ω 1) (hc : ∀ i ∈ T, ‖c i‖ ≤ 7) (x : ↥S.box)
    (hx : burden S ν n l m ω κ ζ T c g x ≠ 0) : x ∈ S.panel n := by
  have hs : ∃ i ∈ T, shift (c i) ω (place n S.o x.val) ≠ 0 := by
    by_contra! hn
    refine hx ?_
    rw [burden,Finset.sum_eq_zero fun i hi => by rw [hn i hi,zero_mul,mul_zero],zero_div]
  obtain ⟨i,hi,hs⟩ := hs
  refine (mem_observedSites _ _ _).mpr (Relative.Probe.frame_inside S.o n (mem_region.mpr ?_))
  by_contra hn
  refine hs ?_
  rw [place_shift]
  exact box_zero (shift_seven hω hc hi) (L := 8) (by norm_num) hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full
end
