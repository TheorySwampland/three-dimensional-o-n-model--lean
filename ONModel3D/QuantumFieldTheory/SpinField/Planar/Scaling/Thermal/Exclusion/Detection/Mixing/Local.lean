module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Chart

/-! A free-cube test at eight times the physical radius controls every
moving positive portion on the twofold cube. The bound is uniform under
refinement, so each radial chart may be chosen after the ultrafilter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open Stress.Fixed (IsBoundedObservable prediction)
open Wall (vacuum)
open NonGaussian (betaChi)
open scoped Topology

open Wall (Observable Pair)
open Selection.Threshold (Fiber)

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {Q : ι → Pair}
    {P : Fiber} {χ : P.Charge} {J : ℕ} {B A d : ℝ}

theorem portion_price (hn : Tendsto N l atTop) (ha : SourceBounds l N Q d A)
    (q : ℕ → ℕ) (s : ℝ) (hs : 0 < s)
    (hq : Tendsto (fun n => (q n : ℝ) / n) atTop (𝓝 s)) :
    ∀ᶠ i in l, ∀ W, Portion (Q i).X (2 * q (N i)) W →
      prediction W (2 * q (N i)) ≤ A / (8*s)^d := by
  have h₁ : Tendsto (fun n => ((4*(2*q n):ℕ):ℝ) / n) atTop (𝓝 (8*s)) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat,← mul_assoc,show (4:ℝ)*2 = 8 by norm_num,
      ← mul_div_assoc] using hq.const_mul (8:ℝ)
  filter_upwards [ha.test _ _ (by positivity) h₁,hn.eventually (hq.eventually (Ioi_mem_nhds hs))]
    with i hi hp W hw
  change 0 < (q (N i) : ℝ) / N i at hp
  have h : 0 < q (N i) := Nat.pos_of_ne_zero (fun he => by simp [he] at hp)
  rw [Delete.Source.prediction_eq (by omega) hw.nonneg]
  exact (integral_mono (W.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
    ((Q i).X.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)) hw.le).trans hi.2.2.1

theorem chart_radial [l.NeBot] (hn : Tendsto N l atTop)
    (ha : SourceBounds l N Q (P.bottom χ) A) (ho : Order P χ)
    (hc : ∀ (q : ℕ → ℕ) (s : ℝ), 0 < s → Tendsto (fun n => (q n : ℝ)/n) atTop (𝓝 s) →
      ∃ (H : Chart P χ l (fun i => 2*q (N i)) J B) (a : ℝ),
        a ≠ 0 ∧ H.Primary (fun i => (Q i).X) a) :
    Radial P χ l N (fun i => (Q i).X) J (B * A / (8:ℝ)^(P.bottom χ)) := by
  intro q s hs hq W hw
  obtain ⟨H,a,h₁,h₂⟩ := hc q s hs hq
  have hA := ha.positive
  have he : B * A / (8:ℝ)^(P.bottom χ) / s^(P.bottom χ) =
      B * (A / (8*s)^(P.bottom χ)) := by
    rw [Real.mul_rpow (by norm_num) hs.le,← mul_div_assoc,div_div]
  rw [he]
  refine H.expansion ho h₁ h₂ ?_ hw (by positivity) ?_
  · filter_upwards [ha.test q s hs hq] with i hi
    exact hi.1.mono (Finset.coe_subset.mpr (Critical.Cut.box_subset (by omega)))
  filter_upwards [portion_price hn ha q s hs hq] with i hi
  exact hi _ (hw i)

theorem chart_decay (ht : Current.BoundedTwist) (hn : Tendsto N l atTop)
    (ha : SourceBounds l N Q (P.bottom χ) A) (hd : 0 ≤ P.bottom χ)
    (ho : Order P χ) (hs : SimpleBottom P χ)
    (hc : ∀ u : Ultrafilter ι, (u : Filter ι) ≤ l →
      ∀ (q : ℕ → ℕ) (s : ℝ), 0 < s → Tendsto (fun n => (q n : ℝ)/n) atTop (𝓝 s) →
      ∃ (H : Chart P χ ↑u (fun i => 2*q (N i)) J B) (a : ℝ),
        a ≠ 0 ∧ H.Primary (fun i => (Q i).X) a) :
    ∃ α C : ℝ, P.bottom χ < α ∧ α ≤ P.bottom χ + 1 ∧ 0 < C ∧
      Decay l N Q α (P.bottom χ) C := by
  refine decay_of_ultra (J := J) (C := B * A / (8:ℝ)^(P.bottom χ)) ?_ ht ha hn hd hs
  intro u hu
  exact chart_radial (hn.mono_left hu)
    ⟨ha.positive,fun q s hs hq => (ha.test q s hs hq).filter_mono hu⟩ ho (hc u hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing
