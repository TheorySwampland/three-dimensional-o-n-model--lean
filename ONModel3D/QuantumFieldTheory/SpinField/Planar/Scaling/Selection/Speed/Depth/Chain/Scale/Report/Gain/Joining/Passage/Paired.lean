module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Moments
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Gradient.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive.Stationary
import Mathlib.Tactic.Positivity

/-! Use the integrated estimate to recover the single-site
derivatives, then calibrate the very same energy by the annulus
of the stationary law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage

open Filter Finset Reference
open Recovery.Letter (Word)
open Carrier.Contact (Words)
open scoped Topology Classical

open Carrier
open Meet.Reading (Hilbert)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Carrier.Balance (NormLE Schedule Charged)
open Carrier.Tier (Route Slim)
open Real (exp)

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m k M C₀ L₀ k₀ : ℕ} {K₀ c₀ d D c C κ : ℝ} {K : Channel (width m) A}
    {r : Route A (Word A m)} {μ : Schedule} {l : Filter ℕ} {z : ℕ → Letters A}
    {hz : ∀ i, Trace.Strict (z i)} {W : ∀ i, Hilbert (z i)}

section

theorem Moments.calibrated (hm : Moments l hz W) (hκ : 0 < κ)
    (hh : ∀ᶠ i in l, Homogeneous (z i)) (hl : ∀ᶠ i in l, Lower (z i) κ)
    (hc : 0 < c) (hC : 0 < C) (ha : ∀ᶠ i in l, Annular (z i) c C)
    (hc₀ : 0 < c₀) (hw : ∀ᶠ i in l, Trial.Whole (z i) (canon (hz i) (W i)) M C₀ L₀ K₀ k₀ c₀)
    (hk : 1 ≤ k) :
    ∃ d > (0:ℝ), ∃ D > (0:ℝ), ∀ᶠ i in l,
      Carrier.Relative.Calibrated (z i) k d D (canon (hz i) (W i)) := by
  obtain ⟨d,hd,D,hD,hv⟩ := hm k hk
  have h₁ : 0 < 1-exp (-(d/2)) := sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (half_pos hd)))
  have h₂ : 0 < D*exp d*(1-exp (-(d/2)))⁻¹ := by positivity
  obtain ⟨r,hr,B,hB,ht⟩ := of_potential hc hC hκ hk (half_pos hd) h₂
  refine ⟨r,hr,B,hB,?_⟩
  filter_upwards [hh,hl,ha,hw,hv] with i hh' hl' ha' hw' hv'
  have hf := hv'.decays (by omega) hd
  have hp := hw'.potential hc₀ hl' hκ hh' (hf.mono (by omega) le_rfl le_rfl) (half_pos hd) ha' hc
  exact ht hl' hh' ha' hp hf

end

/-! One side of the stationary comparison. Its input and output
are different representatives of exactly the same average. No
symmetry of the internal alphabet of a disclosure is needed. -/

section

open Recovery.Letter.Restart.Symmetry (Group3)
open Carrier.Tier (average Symmetric)
open Feedback (summed)

variable {β : Group3 →* Equiv.Perm A}

open Carrier.Spin.Drive (Adjacent calibrated_average)
open Balance (Screened)
open Meet.Reading (positive)

def Paired (β : Group3 →* Equiv.Perm A) (K : Channel (width m) A)
    (hκ : 0 < κ) (μ : Schedule) (r : Route A (Word A m)) (l : Filter ℕ) (z : ℕ → Letters A)
    (f : ℕ → ∀ r, Word A r → ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ d > (0:ℝ), ∃ D > (0:ℝ), ∀ᶠ i in l,
    Adjacent β K hκ μ r k d D (z i) (z i) (average β (f i)) (f i)

theorem paired (hκ : 0 < κ) (hh : ∀ᶠ i in l, Homogeneous (z i))
    (hl : ∀ᶠ i in l, Lower (z i) κ) (hs : ∀ᶠ i in l, K.push (z i) = z i)
    (ht : ∀ᶠ i in l, Symmetric β (z i))
    (hf : ∀ k : ℕ, 1 ≤ k → ∃ d > (0:ℝ), ∃ D > (0:ℝ),
      ∀ᶠ i in l, Carrier.Relative.Calibrated (z i) k d D (canon (hz i) (W i)))
    (he : ∃ d > (0:ℝ), ∃ D > (0:ℝ), ∀ᶠ i in l, Screened μ r (z i) (hz i) d D)
    (hm : Moments l hz W) (hu : Updates β μ r K l hz W) :
    Paired β K hκ μ r l z (fun i => canon (hz i) (W i)) := by
  intro k hk
  obtain ⟨d₀,hd₀,D₀,hD₀,hf⟩ := hf k hk
  obtain ⟨d₁,hd₁,D₁,hD₁,he⟩ := he
  obtain ⟨d₂,hd₂,D₂,_,hg⟩ := hm.charged hu hk
  refine ⟨_,lt_min hd₀ (lt_min hd₁ hd₂),max D₀ (max D₁ D₂),hD₀.trans_le (le_max_left _ _),?_⟩
  filter_upwards [hh,hl,hs,ht,hf,he,hg] with i hh hl hs ht hf he hg
  have h := hf.mono (min_le_left d₀ (min d₁ d₂)) (le_max_left D₀ (max D₁ D₂))
  have ha := calibrated_average ht (hz i) hk h
  refine ⟨⟨hh,hl,ht,ha⟩,⟨hh,hl,ht,h⟩,?_,hs,
    he.mono hD₁.le ((min_le_right _ _).trans (min_le_left _ _))
      ((le_max_left _ _).trans (le_max_right _ _)),
    (hg hh hs).mono ((min_le_right _ _).trans (min_le_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _))⟩
  rw [average_twice]
  exact ha

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage
end
