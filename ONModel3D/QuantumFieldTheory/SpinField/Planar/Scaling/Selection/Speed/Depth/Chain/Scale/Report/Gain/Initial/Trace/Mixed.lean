module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The same horizon covers a sparse annulus and every allowed box when the first chain is stationary and the second consists of physical readings. -/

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
open NonGaussian (betaChi)
open Real

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ν : ProbabilityMeasure Ω} {m M : ℕ} {r : Route A (Word A m)}
    {η κ y ε d Q α D : ℝ} {p q : ℕ → Letters A}

namespace Rate

theorem guarded_mixed {u : Rate ν η M} (hm : 1 ≤ m) (hκ : 0 < κ) (hε : 0 < ε)
    (hf : Frame r.length (radius m r.length (u.h d)) (u.h d) d Q)
    (hs : Screening ν η (u.h d) (u.error d)) (ha : Paid ν (u.thin y ε d) r)
    (hw : Fits (u.whole d) α D) (hb : Guarded (testMode M ε d) ν (u.thin y ε d) r)
    (hk : ((u.thin y ε d).k:ℝ) ≤ d^(-(ε/2)))
    (hp : Leading ν m r η κ α D (testMode M ε d).ok (u.h d) p)
    (hq : Backed ν m r η κ (u.h d) q)
    (hd : ∀ i ≤ u.h d, (record (p i) (q i) (box (radius m r.length (u.h d)))).moment 2 ≤ d)
    {W : Finset Site} (hW : W ⊆ box (outer d)) :
    ∃ k : ℕ, Cover p q (radius m r.length (u.h d)) (u.h d) (record (p 0) (q 0) W)
      (length r.length (u.h d) W) (d^(6*(M:ℝ))) (d^(5*y)) (d^(6*(M:ℝ))) k ∧
      (k:ℝ) ≤ Q*d^(-(ε/2)) := by
  have a := schedule (u := u) hm hf.pos hs ha
  have hb := a.mixed hw hb hκ hp hq hd (hW.trans (Critical.Cut.box_subset hf.reaches)) (hf.fits hW)
  have hu := one_le_rpow_of_pos_of_le_one_of_nonpos hf.pos hf.small
    (show -(ε/2) ≤ 0 by linarith only [hε])
  exact ⟨_,Built.cover (hb.weaken le_rfl le_rfl hf.budget),hf.badges hu hk⟩

end Rate

set_option maxHeartbeats 600000 in
/-- The annular cover with an arbitrarily small power loss in the large-step count,
and simultaneous volume covers at every allowed radius. -/
theorem cover_mixed (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ > (0:ℝ), ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A],
    ∀ (m : ℕ), 1 ≤ m → ∀ (r : Route A (Word A m)) {η κ α D : ℝ},
    0 < η → η ≤ δ → 0 < κ → 0 < α → 0 < D → ∀ y v ε : ℝ, 0 < y → 0 < v → 0 < ε →
    y ≤ 1/30 → v ≤ y/10 → ∀ M : ℕ, 1 ≤ M → ∀ a : ℕ, 4 ≤ a →
    ∃ C ≥ (1:ℝ), ∃ J : ℕ, ∀ᶠ d : ℝ in 𝓝[>] 0, ∃ n K : ℕ,
      1 ≤ n ∧ (n:ℝ) ≤ C*(1-log d)^J ∧ (K:ℝ) ≤ C*(1-log d) ∧
      ∀ p q : ℕ → Letters A,
      Leading ν m r η κ α D (fun x => Reflect.Readout.Separated x d (ε/40) ((quota M:ℝ)+1)) K p →
      Backed ν m r η κ K q →
      (∀ i ≤ K, distance 2 a (p i) (q i) ≤ d) →
      (∃ (N : ℝ) (k : ℕ), Cover p q n K
        (record (p 0) (q 0) (box (⌊d^(-y)⌋₊+4*⌊d^(-v)⌋₊) \ box ⌊d^(-y)⌋₊))
        N (d^(6*(M:ℝ))) (d^(5*y)) (d^(6*(M:ℝ))) k ∧
        N ≤ C*(1-log d)^J*d^(-(2*y+v)) ∧ (k:ℝ) ≤ C*(1-log d)^J*d^(-(ε/2))) ∧
      (∀ R ≤ 8*⌊d^(-(1/30:ℝ))⌋₊, ∃ (N : ℝ) (k : ℕ),
        Cover p q n K (record (p 0) (q 0) (box R)) N (d^(6*(M:ℝ))) 0 0 k ∧
        N ≤ C*(1-log d)^J*(1+(R:ℝ))^3) := by
  obtain ⟨δ,hδ,h⟩ := mixed_rates hν
  refine ⟨δ,hδ,?_⟩
  intro A _ _ _ _ m hm r η κ α D _ hη hκ hα hD y v ε hy hv hε hy' hv' M _ a _
  have hvy : v ≤ y := by linarith only [hy,hv']
  obtain ⟨u,hw⟩ := h hη hα hD M
  obtain ⟨C,hC,J,hF⟩ := u.layout m r.length
  refine ⟨C,hC,J,?_⟩
  filter_upwards [hF,u.screen,u.whole_paid r,u.thin_paid hν hy hy' hε r,
    spacing_small (quota M) hε,u.moment (A := A) m r.length a,
    hw,u.thin_guarded hν hy hy' hε r] with d hf hs ha hb hk hu hw hg
  obtain ⟨hlin,hf⟩ := hf
  refine ⟨radius m r.length (u.h d),u.h d,by unfold radius; omega,hf.radius,hlin,?_⟩
  intro p q hp hq hd
  constructor
  · have hW := band_small hf.pos hf.small hy' hvy
    obtain ⟨k,hc,hk'⟩ := Rate.guarded_mixed (u := u) hm hκ hε hf hs hb hw hg hk hp hq
      (fun i hi => hu _ _ (hd i hi)) hW
    have hX := one_le_rpow_of_pos_of_le_one_of_nonpos hf.pos hf.small
      (show -(2*y+v) ≤ 0 by linarith only [hy,hv])
    exact ⟨_,k,hc,hf.bill hX (band_size hf.pos hf.small hy hvy),hk'⟩
  intro R hR
  have ht : Leading ν m r η κ α D (fun _ => True) (u.h d) p := by
    rcases hp with hp | ⟨hf,he,_⟩
    · exact Or.inl hp
    exact Or.inr ⟨hf,he,True.intro⟩
  obtain ⟨k,hc⟩ := Rate.entire_mixed (u := u) hm hκ hf hs ha hw ht hq (Critical.Cut.box_subset hR)
  exact ⟨_,k,hc,hf.bill (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg R))) (box_size R)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace
end
