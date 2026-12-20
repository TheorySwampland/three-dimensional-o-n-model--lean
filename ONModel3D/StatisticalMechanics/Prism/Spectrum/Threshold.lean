module

public import ONModel3D.StatisticalMechanics.Prism.Spectrum.Rate
public import ONModel3D.StatisticalMechanics.Prism.Spectrum.Gap
public import ONModel3D.StatisticalMechanics.Prism.Spectrum.Half

/-! One finite cross ratio is sufficient in the last criterion of
prism/sampling.md, lines 102–113. The integer rounding of the half-width
preserves the coefficient two. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism.Spectrum

open Filter MeasureTheory
open scoped Topology

open LayerChain

variable {N : ℕ+} {β : ℝ} {hβ : 0 ≤ β} {k : Fin 3} {L r : ℕ → ℕ}

def gap (N : ℕ+) (hβ : 0 ≤ β) (k : Fin 3) (l w : ℕ) : ℝ :=
  let P := (spin N (face k l) hβ).pressure
  slope P (2*l + 2*w) - slope P (2*l - 2*w)

def cubeCross (N : ℕ+) (hβ : 0 ≤ β) (k : Fin 3) (l : ℕ) : ℝ :=
  cross (spin N (face k l) hβ).pressure l l

theorem rate_of_gap (hw : Tendsto r atTop atTop) (hr : ∀ᶠ n in atTop, r n < L n)
    (ht : Tendsto (fun n => gap N hβ k (L n) (r n) - 2 * Real.log (r n : ℝ)) atTop atBot) :
    Rate N hβ k L := by
  refine ⟨r,hw,hr,tendsto_atBot.mpr fun b => ?_⟩
  filter_upwards [hr,hw.eventually (eventually_gt_atTop 0),ht.eventually
    (eventually_le_atBot b)] with n hn hp hb
  exact (sub_le_sub_right ((spin N (face k (L n)) hβ).secant_le_gap hp hn) _).trans hb

theorem rate_of_cross (ht : Tendsto
    (fun l => cubeCross N hβ k l / (l : ℝ) - 2 * Real.log (l : ℝ)) atTop atBot) :
    Rate N hβ k id := by
  refine ⟨fun l => l / 2,Sampling.tendsto_half tendsto_id,?_,tendsto_atBot.mpr fun b => ?_⟩
  · filter_upwards [eventually_ge_atTop 2] with l hl
    exact show l / 2 < l by omega
  · filter_upwards [eventually_ge_atTop 2,(tendsto_half_rate ht).eventually
      (eventually_le_atBot b)] with l hl hb
    exact (sub_le_sub_right ((spin N (face k l) hβ).half_secant_le_cross hl) _).trans hb

theorem rate_of_end_bound {q : ℕ → ℝ}
    (hq : ∀ᶠ l in atTop, ∀ m, cross (spin N (face k l) hβ).pressure l m ≤ q l)
    (ht : Tendsto (fun l => q l / (l : ℝ) - 2 * Real.log (l : ℝ)) atTop atBot) :
    Rate N hβ k id := by
  apply rate_of_cross
  refine tendsto_atBot.mpr fun b => ?_
  filter_upwards [hq,ht.eventually (eventually_le_atBot b)] with l hl hb
  exact (sub_le_sub_right (div_le_div_of_nonneg_right (hl l) (Nat.cast_nonneg l)) _).trans hb

end QFTModel.ONModel3D.StatisticalMechanics.Prism.Spectrum
end
