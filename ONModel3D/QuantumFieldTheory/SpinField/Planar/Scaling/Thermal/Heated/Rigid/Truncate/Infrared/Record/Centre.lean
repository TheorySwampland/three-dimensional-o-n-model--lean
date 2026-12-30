module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Infrared.Record.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Word

/-! Changing the observation center and multiplying the width by a fixed integer. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress
open Stress.Fixed hiding gibbsAverage gibbsAverage_finite
open Detect (Row gibbsAverage)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open scoped Topology

variable {u : ℕ → ℕ} {β : ℕ → ℝ} {l : ℕ → Observable → ℝ}

private theorem translated_reader {B : ℝ} {R r s : ℕ} {f : Observable → ℝ}
    (h : Reader B R f) {z : Site} (hz : z ∈ box r) (hs : r+s ≤ R) :
    Reader B s (shiftedRead f z) := by
  have hc := continuous_move z
  refine ⟨fun X Y hX hY => h.add _ _ (hX.comp hc) (hY.comp hc),
    fun a X hX => h.smul a _ (hX.comp hc),?_⟩
  intro Λ hΛ X hX
  have hm : move z Λ ⊆ box R := by
    intro w hw
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hw
    exact mem_box_norm.mpr ((norm_add_le z x).trans
      ((add_le_add (mem_box_norm.mp hz) (mem_box_norm.mp (hΛ hx))).trans (by exact_mod_cast hs)))
  have he : gibbsAverage B (move z Λ) (X ∘ moveSpin z) =
      gibbsAverage B Λ X ∘ moveSpin z := funext (Heated.Insertion.average_translate hX.measurable z Λ)
  rw [shiftedRead,← he]
  exact h.update _ hm _ (hX.comp hc)

theorem Regularity.translate (h : Regularity u β l) {z : ℕ → Site} {k : ℕ}
    (hz : ∀ᶠ i in atTop, z i ∈ box (k*u i)) :
    AtCentre u β (fun i => shiftedRead (l i) (z i)) := by
  obtain ⟨C,hC,hb⟩ := h.bound
  refine ⟨?_,C,hC,fun n hn δ hδ => ?_⟩
  · filter_upwards [h.reader (k+2) (by omega),hz] with i hi hz'
    exact translated_reader hi hz' (by rw [add_mul])
  filter_upwards [hb (max n k) (by omega) δ hδ,hz] with i hi hz' s hs hs'
  exact hi (z i) (Cut.box_subset (Nat.mul_le_mul_right _ (le_max_right ..)) hz') s hs
    (hs'.trans (Nat.mul_le_mul_right _ (le_max_left ..)))

theorem Regularity.enlarge (h : Regularity u β l) {n : ℕ} (hn : 1 ≤ n) :
    Regularity (fun i => n*u i) β l := by
  obtain ⟨C,hC,hb⟩ := h.bound
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  refine ⟨fun k hk => ?_,C * (n:ℝ)^(95/32:ℝ),by positivity,fun k hk δ hδ => ?_⟩
  · simpa only [mul_assoc] using h.reader (k*n) (Nat.mul_pos hk hn)
  filter_upwards [hb (k*n) (Nat.mul_pos hk hn) (δ*n) (by positivity)] with i hi z hz s hs hs'
  rw [Nat.cast_mul,← mul_assoc] at hs
  rw [mul_assoc] at hi
  have hx := hi z hz s hs hs'
  have he : (s:ℝ) / (u i:ℝ) = n * ((s:ℝ) / (n*u i:ℕ)) := by
    rw [Nat.cast_mul,div_mul_eq_div_div,mul_div_assoc',mul_div_cancel₀ _ hn'.ne']
  rw [he,Real.mul_rpow hn'.le (by positivity),← mul_assoc] at hx
  exact hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR
