module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Clock.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Clock.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Substitution
import Mathlib.Tactic.Positivity

/-! Closing the two timing blocks to one repeated base recovers the original rate map in the same drift ideal. Every coefficient is compared as an element of the whole bounded table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Clock

open Asymptotics Filter Finset Meet Network Selection.Path Selection.Path.Series
open Selection.Path.Move
open scoped Topology

namespace Schedule

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Flow.Frame κ} {N : Flow.Tuning κ} {r : ℕ} {o : F.Tables} {V : Flow.Family → ℝ}
    (B : F.Solvable ι N r o V) (u : Flow.Wide)
    (T : Schedule F)
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a : FormalMultilinearSeries ℝ T.Input (Ladder κ)}
    {g : FormalMultilinearSeries ℝ T.Input (Dual κ)}

set_option maxHeartbeats 2200000
set_option maxRecDepth 5000

variable {l : Filter ℕ} {w : ℕ → ℝ} {p : Family ℕ X (Table.Map F.Tone)}
    {r₀ : FormalMultilinearSeries ℝ (Table.Map F.Tone) (Ladder ι)}
    (hp : F.Paid N F.bound)
    (ha : HasFPowerSeriesAt (T.chart o u) a (T.base o u))
    (hg : HasFPowerSeriesAt (T.inverse o u) g (T.base o u))
    (hr : HasFPowerSeriesAt (B.rates u) r₀ (F.slice o u.width))
    (ho : Tendsto (fun s => origin (p s)) l (𝓝 (F.slice o u.width)))

local notation "H₀" => Move.read (diagonal T.cap) p
local notation "base₀" => T.base o u

include hp ha hg hr ho

theorem identify :
    Close l w (Series.product (multiply B) (atTable a base₀ H₀) (atTable g base₀ H₀))
      (atTable r₀ (F.slice o u.width) p) := by
  obtain ⟨W,hW,h⟩ := T.reading (X := X) B u hp ha hg
  have ht : Tendsto (fun s => origin (H₀ s)) l (𝓝 base₀) :=
    ((diagonal T.cap).continuous.tendsto _).comp ho
  apply Close.of_eventually
  filter_upwards [ht.eventually_mem hW,ho.eventually (Ordinary.all_at (X := X) B u hp hr)]
    with s hs he n x
  refine Table.ext fun q => ?_
  rcases q with ⟨j,b,c⟩
  let θ : X → ℤ → Table.Map F.Tone := fun z _ => (p s).partialSum (n+1) z
  have hd (z : X) (d : T.Index) : (H₀ s).partialSum (n+1) z d = (p s).partialSum (n+1) z := by
    change (∑ i ∈ range (n+1), diagonal T.cap (p s i (fun _ => z))) d = _
    rw [← map_sum]
    rfl
  have hq := h H₀ H₀ s hs hs n j θ hd hd n le_rfl x b c
  have heq : arm B u j b c ∘ θ = armAt B u j b c ∘ (p s).partialSum (n+1) :=
    funext fun z => arm_const B u j b c _
  rw [heq,he (p s) rfl n n le_rfl j b c x] at hq
  have hn : (1/2:ℝ)^j ≠ 0 := by positivity
  exact mul_left_cancel₀ hn (mul_left_cancel₀ hn hq.symm)

theorem aligned {v : Family ℕ X X} {H : Family ℕ X T.Input} (hw : PositiveScale l w)
    (hd : (fun s => origin (v s)) =O[l] w) (hb : BoundedCoeff l p)
    (hH : BoundedCoeff l H) (hh : Tendsto (fun s => origin (H s)) l (𝓝 base₀))
    (hm : Modulo l w v H H₀) :
    Modulo l w v (Series.product (multiply B) (atTable a base₀ H) (atTable g base₀ H))
      (atTable r₀ (F.slice o u.width) p) := by
  have ht : Tendsto (fun s => origin (H₀ s)) l (𝓝 base₀) :=
    ((diagonal T.cap).continuous.tendsto _).comp ho
  have hv : BoundedCoeff l H₀ := bounded_linear _ hb
  have hA : Modulo l w v (atTable a base₀ H) (atTable a base₀ H₀) :=
    substitute_modulo ha hH hv ht hw hd hm
  have hG : Modulo l w v (atTable g base₀ H) (atTable g base₀ H₀) :=
    substitute_modulo hg hH hv ht hw hd hm
  exact (hA.left (multiply B) (Evaluates.field hg hH hh hw.zero).bounded).trans
    ((hG.right (multiply B) (Evaluates.field ha hv ht hw.zero).bounded).trans
      ((T.identify B u hp ha hg hr ho).modulo v))

end Schedule

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Clock
end
