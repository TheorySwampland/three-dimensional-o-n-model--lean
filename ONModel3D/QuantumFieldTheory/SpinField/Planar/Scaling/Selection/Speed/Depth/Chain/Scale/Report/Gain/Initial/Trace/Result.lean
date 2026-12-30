module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Thin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A common logarithmic horizon covers both the washing annulus and all reflection boxes. Only adjacent pairs of the chains need physical realizations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace

open Finset Filter Meet MeasureTheory StatisticalMechanics Reference
open Carrier.Tier (Route coarse duo Masks)
open Recovery.Letter (Sensor Word)
open Recovery.Letter.Restart (Repeated)
open UniqueCFT.Report (Law)
open scoped Classical Topology
local notation "Ω" => SpinConfiguration 2
open Meet.Reading (record)
open Real NonGaussian

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ν : ProbabilityMeasure Ω}

set_option maxHeartbeats 600000 in
/-- The annular cover with an arbitrarily small power loss in the large-step count,
and simultaneous volume covers at every allowed radius. -/
theorem cover (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ > (0:ℝ), ∀ (m : ℕ), 1 ≤ m → ∀ (r : Route A (Word A m)) {η κ : ℝ},
    0 < η → η ≤ δ → 0 < κ → ∀ y v ε : ℝ, 0 < y → 0 < v → 0 < ε →
    y ≤ 1/30 → v ≤ y/10 → ∀ M : ℕ, 1 ≤ M → ∀ a : ℕ, 4 ≤ a →
    ∃ C ≥ (1:ℝ), ∃ J : ℕ, ∀ᶠ d : ℝ in 𝓝[>] 0, ∃ n K : ℕ,
      1 ≤ n ∧ (n:ℝ) ≤ C*(1-log d)^J ∧ (K:ℝ) ≤ C*(1-log d) ∧
      ∀ p q : ℕ → Letters A, Backed ν m r η κ K p → Backed ν m r η κ K q →
      (∀ i ≤ K, distance 2 a (p i) (q i) ≤ d) →
      (∃ (N : ℝ) (k : ℕ), Cover p q n K
        (record (p 0) (q 0) (box (⌊d^(-y)⌋₊+4*⌊d^(-v)⌋₊) \ box ⌊d^(-y)⌋₊))
        N (d^(6*(M:ℝ))) (d^(5*y)) (d^(6*(M:ℝ))) k ∧
        N ≤ C*(1-log d)^J*d^(-(2*y+v)) ∧ (k:ℝ) ≤ C*(1-log d)^J*d^(-(ε/2))) ∧
      (∀ R ≤ 8*⌊d^(-(1/30:ℝ))⌋₊, ∃ (N : ℝ) (k : ℕ),
        Cover p q n K (record (p 0) (q 0) (box R)) N (d^(6*(M:ℝ))) 0 0 k ∧
        N ≤ C*(1-log d)^J*(1+(R:ℝ))^3) := by
  obtain ⟨δ,hδ,h⟩ := rates hν
  refine ⟨δ,hδ,?_⟩
  intro m hm r η κ _ hη hκ y v ε hy hv hε hy' hv' M _ a _
  have hvy : v ≤ y := by linarith only [hy,hv']
  obtain ⟨u⟩ := h hη M
  obtain ⟨C,hC,J,hF⟩ := u.layout m r.length
  refine ⟨C,hC,J,?_⟩
  filter_upwards [hF,u.screen,u.whole_paid r,u.thin_paid hν hy hy' hε r,
    spacing_small (quota M) hε,u.moment (A := A) m r.length a] with d hf hs ha hb hk hu
  obtain ⟨hlin,hf⟩ := hf
  refine ⟨radius m r.length (u.h d),u.h d,by unfold radius; omega,hf.radius,hlin,?_⟩
  intro p q hp hq hd
  constructor
  · have hW := band_small hf.pos hf.small hy' hvy
    obtain ⟨k,hc,hk'⟩ := Rate.guarded (u := u) hm hκ hε hf hs hb hk hp hq
      (fun i hi => hu _ _ (hd i hi)) hW
    have hX := one_le_rpow_of_pos_of_le_one_of_nonpos hf.pos hf.small
      (show -(2*y+v) ≤ 0 by linarith only [hy,hv])
    exact ⟨_,k,hc,hf.bill hX (band_size hf.pos hf.small hy hvy),hk'⟩
  intro R hR
  obtain ⟨k,hc⟩ := Rate.entire (u := u) hm hκ hf hs ha hp hq (Critical.Cut.box_subset hR)
  exact ⟨_,k,hc,hf.bill (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg R))) (box_size R)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace
end
