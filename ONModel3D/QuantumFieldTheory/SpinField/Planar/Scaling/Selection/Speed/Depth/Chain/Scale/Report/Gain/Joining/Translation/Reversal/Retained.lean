module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Iteration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Program

/-! Finite sums over legal occupied branches are holomorphic, including all divisors fixed by the unmarked program. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology


open Vacuum (pieces distant)
open Translation.Packet (Reading labels packets mem_packets total value)
open Stress.Fixed.Construction.Mesh.Root
open Shield.Frontier.Letter (Mesh Register)
open Precision.Count (Connected)
open scoped Classical Topology
open Real (exp)
open Filter Metric

variable {m j n N ℓ k p : ℕ} {H r u δ s B c v : ℝ} {t : ℂ}
    {U U' : ℕ → Finset Site} {M X W : Finset Site}
    {D S P V : Finset (Finset Site)} {z b : Reading}
    {q q' : ℂ → Reading} {w : ℕ → Finset Site → ℂ}
    {R : Register Site}

open Translation.Packet (grid seedRegister firstRegister remaining)
open Attach (starts)
open Reflect.Readout (Reads)
variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {Z : Tilt A} {F : Test A} {g f : Finset Site → ℂ}

open Translation.Packet (capacity)
variable {κ C : ℝ} {G L : ℂ → Finset Site → ℂ}

variable {cost : Finset Site → ℝ}
    {h : Program m H U N Z M F G L w s κ C B c}

theorem Smooth.short (h : Smooth t (U 1) q) (hr : Legal m H U N (q t) t)
    (hj : j+n ≤ N) (hf : Smooth t (U (j+1)) q') :
    AnalyticAt ℂ (fun z => Reversal.short m H U z (q z) j M D (q' z) n) t := by
  induction n generalizing j M D q' with
  | zero =>
    simp only [Reversal.short]
    exact hf ∅ (by simp [support])
  | succ n ih =>
    simp only [Reversal.short]
    refine analyticAt_fun_sum _ fun V hv => (analyticAt_id.pow _).mul ?_
    have hu := (Packet.mem_packets.mp (mem_filter.mp hv).2).1
    exact ih (by omega) (h.descend hr (by omega) hf hu)

omit [MeasurableSingletonClass A] in
theorem Program.analytic_launch (h : Program m H U N Z M F G L w s κ C B c)
    (ht : t ∈ ball (0:ℂ) s) (hℓ : ℓ ≤ N)
    (hw : W ∈ starts (grid Z.zone h.nonneg) (seedRegister m M) Z.zone) :
    AnalyticAt ℂ (launchValue m H h.nonneg U ℓ Z M G L W) t := by
  have h₁ : Smooth t (U 1) (fun z => read (G z)) := by
    rw [h.plain.start]
    exact fun _ hD => (h.analytic _ ht _ hD).1
  have h₂ : Smooth t (U 1) (fun z => inserted (L z) W) := by
    rw [h.plain.start]
    exact fun _ hD => (h.analytic _ ht _ (union_subset (mem_powerset.mp (mem_filter.mp hw).1) hD)).2
  exact h₁.short (h.legal t ht) (by omega : 0+ℓ/4 ≤ N) h₂

omit [MeasurableSingletonClass A] in
theorem Program.analytic_kept (h : Program m H U N Z M F G L w s κ C B c)
    (hℓ : ℓ ≤ N) :
    AnalyticOnNhd ℂ (kept m H h.nonneg U ℓ Z M G L) (ball 0 s) :=
  fun _ ht => analyticAt_sum _ fun _ hw =>
    (analyticAt_id.pow _).mul (h.analytic_launch ht hℓ hw)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
