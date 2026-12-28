module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Local

/-! One initial measurement of the primary suffices. The remaining
hypothesis on readings of bounded prediction concerns only the first
reflection plane and dense exterior tests. -/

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
    {P : Fiber} {χ : P.Charge} {J : ℕ} {B A : ℝ}

theorem transport_decay [CompleteSpace P.E] (ht : Current.BoundedTwist)
    (hn : Tendsto N l atTop) (ha : SourceBounds l N Q (P.bottom χ) A) (hd : 0 ≤ P.bottom χ)
    (ho : Order P χ) (hs : SimpleBottom P χ) (hh : RegularHeat P) (hb : 0 ≤ B)
    (hc : ∀ u : Ultrafilter ι, (u : Filter ι) ≤ l →
      ∀ (q : ℕ → ℕ) (s : ℝ), 0 < s → Tendsto (fun n => (q n : ℝ)/n) atTop (𝓝 s) →
      ∃ (H : Transport P χ ↑u (fun i => 2*q (N i)) J) (a : ℝ),
        H.Initial B ∧ a ≠ 0 ∧ Observed (H.C 0) (fun i => (Q i).X)
          (fun i => distance (2*q (N i)) J) (H.T 0 (a • P.ground χ))) :
    ∃ α C : ℝ, P.bottom χ < α ∧ α ≤ P.bottom χ + 1 ∧ 0 < C ∧
      Decay l N Q α (P.bottom χ) C := by
  refine chart_decay (J := J) (B := B) ht hn ha hd ho hs ?_
  intro u hu q s ht hq
  obtain ⟨H,a,hi,ha',h₁⟩ := hc u hu q s ht hq
  refine ⟨H.chart hh hb hi,a,ha',H.primary hh hb hi ?_ h₁⟩
  filter_upwards [(ha.test q s ht hq).filter_mono hu] with i hi
  exact hi.1.mono (Finset.coe_subset.mpr (Critical.Cut.box_subset (by omega)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing
