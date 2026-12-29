module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Segment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Column

/-! A finite physical restart and its entrywise limit at a fixed lookback depth. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain

open Critical Filter MeasureTheory NonGaussian Reference
open Meet.Restart (Regular Tight boxUnit joint)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m : ℕ} {K : Channel (width m) A} {U : Reader A}

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem report_restart_start (hK : Meet.Mixing.Interior K) (ht : Tight U) (hS : IsRawField S)
    (z : Spacing → Spacing) (L a : ℕ) :
    report (fun i => a ≤ i) hK ht hS z L a = Meet.Restart.sensor ht hS z (radius m L a) := by
  cases a with
  | zero => rfl
  | succ a => simp only [report,Nat.not_succ_le_self,↓reduceIte]

theorem report_segment_mass {P : ℕ → Prop} (hK : Meet.Mixing.Interior K) (ht : Tight U)
    (hS : IsRawField S) (z : Spacing → Spacing) (L : ℕ) {a k : ℕ}
    (h : ∀ i, a ≤ i → i < a+k → P i) (N : ℕ) (v : Word A N) :
    (report P hK ht hS z L (a+k)).mass ν v =
      entries (K.push^[k] (run P K (initial ν S z U m L) a)) (box N) v := by
  rw [mass,iterate K _ h]

theorem report_restart_mass (hK : Meet.Mixing.Interior K) (ht : Tight U) (hS : IsRawField S)
    (z : Spacing → Spacing) (L a k N : ℕ) (v : Word A N) :
    (report (fun i => a ≤ i) hK ht hS z L (a+k)).mass ν v =
      entries (K.push^[k] (initial ν S z U m L a)) (box N) v := by
  rw [report_segment_mass hK ht hS z L (fun _ hi _ => hi)]
  have hstart : run (fun i => a ≤ i) K (initial ν S z U m L) a = initial ν S z U m L a := by
    cases a with
    | zero => rfl
    | succ a => simp only [run,Nat.not_succ_le_self,↓reduceIte]
  rw [hstart]

private theorem initial_iterate_limit {l : Filter ℕ} {q : ℕ → Letters A} {u : Letters A}
    (K : Channel (width m) A)
    (h : ∀ (V : Finset Site) (v : ↥V → A),
      Tendsto (fun n => entries (q n) V v) l (𝓝 (entries u V v)))
    (k : ℕ) (V : Finset Site) (v : ↥V → A) :
    Tendsto (fun n => entries (K.push^[k] (q n)) V v) l (𝓝 (entries (K.push^[k] u) V v)) := by
  induction k generalizing V with
  | zero => exact h V v
  | succ k ih =>
    simp only [Function.iterate_succ_apply',K.update]
    exact tendsto_finsetSum _ fun w _ => (ih _ w).mul_const _

theorem report_restart_limit {p : RealTest} {Q : FieldLaw 2} {c : Spacing}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (hc : (joint hν S p Q c).NeBot)
    (hu : Regular U) (ht : Tight U) (hm : 0 < m) (hK : Meet.Mixing.Interior K) (L k : ℕ)
    (hs : Tendsto (fun n => n-k) (axis ν S p Q m L) (axis ν S p Q m L))
    (N : ℕ) (v : Word A N) :
    Tendsto (fun n => (report (fun i => n-k ≤ i) hK ht hS (boxUnit hν) L n).mass ν v)
      (axis ν S p Q m L)
      (𝓝 (entries (K.push^[k] (U.sensor.draw (Q.map (fun ω => c.val • ω)))) (box N) v)) := by
  have hi (V : Finset Site) (w : ↥V → A) :=
    (initial_limit hν hS hp hQ hc hu hm L V w).comp hs
  refine (initial_iterate_limit K hi k (box N) v).congr' ?_
  have hk : ∀ᶠ n in axis ν S p Q m L, k ≤ n :=
    (eventually_ge_atTop k).filter_mono (show axis ν S p Q m L ≤ atTop from inf_le_left)
  filter_upwards [hk] with n hn
  refine (report_restart_mass (ν := ν) hK ht hS (boxUnit hν) L (n-k) k N v).symm.trans ?_
  exact congrArg (fun j => (report (fun i => n-k ≤ i) hK ht hS (boxUnit hν) L j).mass ν v)
    (Nat.sub_add_cancel hn)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain
end
