module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance.Table

/-! The first moments of mixed differences are measured before
choosing a spatial kernel. The zeroth order is the total variation
at the center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance

open MeasureTheory StatisticalMechanics PhaseDiagram
open LayerBridge.Surface
open Angle
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)

variable {ν μ : ProbabilityMeasure (SpinConfiguration 2)}
    {D C S : Finset Site} {β : ℝ} {σ τ : SpinConfiguration 2}
open Plan.Scale
open Smoothing (K mass w)

variable {b s n r d p : ℕ} {o : Site} {A M : ℝ}

def Difference (ν : State) (b : ℕ) (F : ℕ → ℕ → ℝ) : Prop :=
  ∀ (o : Site) (r d : ℕ), 1 ≤ r → 128 * r ≤ d →
    ∀ L : List (Fin 3), L.length = b → ∀ z ∈ box (d / 64),
    (∫ a, |Smoothing.mixed L (fun x => table ν r d o x a - 1) z|
      ∂(Collar.localLaw o d).toMeasure.prod (base ν (box r))) ≤ F r d / (d : ℝ) ^ b

theorem centered_kernel (hb : 1 ≤ b) (hs : 1 ≤ s) (f : Site → ℝ) :
    K b s (fun x => f x - 1) = K b s f - 1 := by
  have he := map_sub (Smoothing.operator b s) f (fun _ => 1)
  exact he.trans (congrArg (K b s f - ·) (Smoothing.constant hb hs 1))

variable {F : ℕ → ℕ → ℝ} {t : ℕ}

theorem Difference.center (h : Difference ν 0 F) (hν : IsFreeBoundaryState betaChi ν)
    (hr : 1 ≤ r) (hd : 128 * r ≤ d) (o : Site) :
    (∫ σ, variation.score betaChi ν (move o (box d)) (move o (box r)) σ
      ∂(Collar.localLaw o d).toMeasure) ≤ F r d := by
  have hc : Continuous fun a => |table ν r d o 0 a - 1| :=
    ((continuous_table _ _ _ _ _).sub continuous_const).abs
  have hz : (0 : Site) ∈ box (d / 64) := by simp [box, Fintype.mem_piFinset]; positivity
  have he := h o r d hr hd [] rfl 0 hz
  simp only [Smoothing.mixed, List.foldr_nil, pow_zero, div_one] at he
  rw [integral_prod _ (hc.integrable_of_hasCompactSupport (.of_compactSpace _))] at he
  simp_rw [← variation.moving_score hν]
  simpa only [table, Function.uncurry_apply_pair, add_zero, gap] using he

theorem Difference.between (h : Difference ν b F) (hb : 1 ≤ b)
    (hr : 1 ≤ r) (hd : 128 * r ≤ d) (o : Site) (ha : 0 ≤ F r d)
    (hs : 1 ≤ s) (ht : s ≤ t) (ht' : 64 * b * t ≤ d) :
    (∫ σ, detail ν r d o b s t σ ∂(Collar.localLaw o d).toMeasure) ≤
      2 * mass b * (t : ℝ) ^ b * (F r d / (d : ℝ) ^ b) := by
  let π := (Collar.localLaw o d).toMeasure.prod (base ν (box r))
  let G (x : Site) (a : SpinConfiguration 2 × Pattern 2 (box r)) := table ν r d o x a - 1
  have hg (x) : Integrable (G x) π :=
    ((continuous_table ν r d o x).sub continuous_const).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hu : b * t ≤ d / 64 := by
    rw [Nat.le_div_iff_mul_le (by decide), mul_comm, ← mul_assoc]
    exact ht'
  have he := Smoothing.between b hs ht π G hg (div_nonneg ha (by positivity))
    (fun L hL z hz => h o r d hr hd L hL z
      (Finset.mem_of_subset (monotone_nat_of_le_succ Pressure.box_succ hu) hz))
  rw [integral_detail]
  simp only [G, centered_kernel hb hs, centered_kernel hb (hs.trans ht), sub_sub_sub_cancel_right]
    at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance
end
