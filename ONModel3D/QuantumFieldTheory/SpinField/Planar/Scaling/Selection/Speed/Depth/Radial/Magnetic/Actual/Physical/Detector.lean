module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Physical.Choose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interior.Window
import Mathlib.Tactic.Positivity

/-! The recorded sequence supplies both the moving matrix and the
kernel for the measured constraint on its full right half. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Physical

open Filter Finset MeasureTheory Reference
open Meet.Reading (Hilbert positive)
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Spin (Stage Reads Admissible)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (Measurement Entry Recorded Active chain)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open NonGaussian (betaChi)
open Thermal.Exclusion.Wall.Prediction (Pin)
open scoped Classical

local notation "Ω" => SpinConfiguration 2
open Chain.Scale.Report.Gain.Carrier.Spin.Run (Available Matched Moments)
open Chain.Scale.Report.Gain.Carrier.Spin.Sweep (Trends padded)
open Chain.Scale.Report.Gain.Carrier.Recursion (Moving)
open Real (exp log)

variable {A I : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    [Fintype I] {m : ℕ} {ν : ProbabilityMeasure Ω} {U : Channel (width m) A}
    {β : Group3 →* Equiv.Perm A} {q : ℕ → Letters A} {Y : Measurement I ν U β q}
variable {ι : Type} {l : Filter ℕ} {G : Filter ι} {a K : ι → ℕ} {B d D r : ℝ}
    {e : ∀ s, Record I q (a s)} {h : ∀ s j S x, 0 < entries (chain q (a s) j) S x}
variable [G.NeBot] {M₀ : ℕ → (I → ℝ) →L[ℝ] I → ℝ} {v : Letters A}
    {L₀ : ℕ → (I → ℝ) →ₗ[ℝ] Hilbert v}
    (g : Bundle Y l G a K e B d D r)
    (u : Trends G K (fun s => (e s).data.history) M₀ L₀)
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {N L : ℕ} {S : ι → ℕ} {κ ε η C ω : ℝ}
    {hc : Meet.Mixing.Interior U} {hκ : 0 < κ} {hq : ∀ s j, Lower (chain q (a s) j) κ}
    {E : Detector A X} {hN : E.sites ⊆ box N} {hs : ∀ s, N ≤ S s}
    {hfix : U.push v = v} {hv : Homogeneous v}

include g u

theorem Bundle.moving (h : ∀ s j S x, 0 < entries (chain q (a s) j) S x)
    (hD : 0 < D) (hr : r ∈ Set.Ioo (0:ℝ) 1) :
    Moving G K (fun s => padded (K s) (e s).data.history.M M₀) M₀ (-log r) D := by
  have hc := neg_pos.mpr (Real.log_neg hr.1 hr.2)
  refine u.matrices.moving u.growing hc.le hD.le ?_
  filter_upwards [g.estimates] with s hg j hj i hi x
  exact ((hg (h s)).kernel j (by omega) i hi x).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Spin.Sweep.rate_step hr.1 le_rfl hi.le) hD.le) (norm_nonneg _))

theorem Bundle.sensor (hB : Sensor.Bounds ν η L 2 m ω d C) (hC : 0 < C)
    (hD : 0 < D) (hr : r ∈ Set.Ioo (0:ℝ) 1) (hd : 0 < d)
    (ho : (0:Site) ∉ U.cell) (hm : 0 < m) (hε : ε ≤ η) (hp : Lower v κ)
    (hh : ∀ s j, Homogeneous (chain q (a s) j))
    (hn : ∀ᶠ s in G, K s+2*N+4 ≤ S s)
    (hw : Interior.Windows G ν hc (fun s => chain q (a s)) κ ε L K) :
    Sensor.Kernel G K (fun s => Sensor.row hc hκ (hq s) (hs s) E hN
      (K s) (K s) (e s).data.history.L)
      (Sensor.panel hfix hv E hN L₀) (min ω (-log r)) (Sensor.factor E hN I C D) ∧
      Sensor.Absolute hfix hv E hN L₀ := by
  have hc' := neg_pos.mpr (Real.log_neg hr.1 hr.2)
  obtain ⟨hu,hl⟩ := u.center u.growing (.of_forall fun _ => by omega)
  refine hB.kernel hfix hv E hN hc hκ hq hs (fun s => (e s).data.history.L) L₀ hC.le hD.le
    ho hm hε hc' hd le_rfl hp u.growing u.growing (hn.mono fun _ h => ⟨le_rfl,h⟩)
    (hw.mono fun s h => ⟨_,_,_,_,h (K s) (K s) (by omega)⟩) hh ?_ hu hl
  filter_upwards [g.estimates] with s hg j hj i hi z
  exact ((hg (fun j => positive (hq s j) hκ)).layer j (by omega) i hi z).mono
    le_rfl le_rfl (mul_le_mul_of_nonneg_left (Spin.Sweep.rate_step hr.1 le_rfl hi.le) hD.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Physical
