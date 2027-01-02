module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Measure.Base

/-! Bounded convergence for a normal row uses only the graph region on
which the row is supported. Uniformity elsewhere is unnecessary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Polar

open Filter Network
open Letter.Period.Magnetic (N)
open scoped Classical Topology

variable {Ω I : Type} [MeasurableSpace Ω] {l : Filter I} [l.IsCountablyGenerated]
    {B : ℝ} {m : N Ω} {f : I → Table.Map Ω} {v : Table.Map Ω} {S : Set Ω}

theorem normal_limit (m : N Ω) (hB : 0 ≤ B) (hb : ∀ᶠ i in l, ‖f i‖ ≤ B)
    (h : ∀ x, Tendsto (fun i => f i x) l (𝓝 (v x))) :
    Tendsto (fun i => N.eval Ω m (f i)) l (𝓝 (N.eval Ω m v)) := by
  refine tendsto_iff_seq_tendsto.mpr fun a ha => ?_
  let u (n : ℕ) : Table.Map Ω := if ‖f (a n)‖ ≤ B then f (a n) else 0
  have he : ∀ᶠ n in atTop, u n = f (a n) :=
    (ha.eventually hb).mono fun _ hn => ite_eq_left hn
  have hu (n) : ‖u n‖ ≤ B := by
    unfold u
    split
    · assumption
    rw [norm_zero]
    exact hB
  have ht (x) : Tendsto (fun n => u n x) atTop (𝓝 (v x)) :=
    ((h x).comp ha).congr' (he.mono fun _ hn => congrArg (fun g : Table.Map Ω => g x) hn.symm)
  exact (N.bounded_convergence m hu ht).congr'
    (he.mono fun _ hn => congrArg (N.eval Ω m) hn)

def restrict (hs : MeasurableSet S) (u : Table.Map Ω) : Table.Map Ω :=
  Table.ofBound (S.indicator u) ((Table.measurable u).indicator hs) ‖u‖ fun x => by
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      exact (Table.norm_le (norm_nonneg u)).mp le_rfl x
    rw [Set.indicator_of_notMem hx,norm_zero]
    exact norm_nonneg _

theorem normal_on (hs : MeasurableSet S)
    (hm : ∀ u : Table.Map Ω, (∀ x ∈ S, u x = 0) → N.eval Ω m u = 0)
    (hB : 0 ≤ B) (hb : ∀ᶠ i in l, ∀ x ∈ S, ‖f i x‖ ≤ B)
    (h : ∀ x ∈ S, Tendsto (fun i => f i x) l (𝓝 (v x))) :
    Tendsto (fun i => N.eval Ω m (f i)) l (𝓝 (N.eval Ω m v)) := by
  have he (u : Table.Map Ω) : N.eval Ω m u = N.eval Ω m (restrict hs u) := by
    rw [← sub_eq_zero,← map_sub]
    refine hm _ fun x hx => ?_
    change u x - S.indicator u x = 0
    rw [Set.indicator_of_mem hx,sub_self]
  rw [show (fun i => N.eval Ω m (f i)) = (fun i => N.eval Ω m (restrict hs (f i))) from
    funext fun i => he (f i),he v]
  refine normal_limit m hB ?_ ?_
  · filter_upwards [hb] with i hi
    refine (Table.norm_le hB).mpr fun x => ?_
    change ‖S.indicator (f i) x‖ ≤ B
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      exact hi x hx
    rw [Set.indicator_of_notMem hx,norm_zero]
    exact hB
  intro x
  change Tendsto (fun i => S.indicator (f i) x) l (𝓝 (S.indicator v x))
  by_cases hx : x ∈ S
  · simpa only [Set.indicator_of_mem hx] using h x hx
  simp only [Set.indicator_of_notMem hx]
  exact tendsto_const_nhds

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Polar
end
