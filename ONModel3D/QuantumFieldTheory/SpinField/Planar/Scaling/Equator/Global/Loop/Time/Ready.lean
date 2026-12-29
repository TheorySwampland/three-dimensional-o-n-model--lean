module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Drift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Schedule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Recovery.Calm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Compact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Existence
import Mathlib.Tactic.NormNum

/-! Matching the two physical estimates at a common exponent and
selecting a quiet realization of the normalized magnetic field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time

open Filter MeasureTheory Real Set
open UniqueCFT.Selection UniqueCFT.Selection.Loop
open scoped Topology
open StatisticalMechanics Critical
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open NonGaussian (betaChi)
open Plane (entropy)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {α p z C γ q : ℝ} {T t : ℕ → ℝ} {k : ℕ → ℕ}

/-- The same threshold controls every moving-angle comparison and
every fixed-angle observation. The table is bounded in the order
of limits used for compactness. -/
structure Ready (S : Finset Sweep.Site → ℝ) (α p z : ℝ) (T : ℕ → ℝ) (C γ : ℝ) : Prop where
  alpha : α ∈ Ioo (0:ℝ) (1/64)
  power : p ∈ Ioc (0:ℝ) (1/384)
  size : exp z ≤ 1/32
  monotone : Monotone T
  cost : 0 ≤ C
  rate : γ ∈ Ioc (0:ℝ) (7/50)
  bounded : Quiet.Bounded (Window.table (potential S α p) z)
  angle : Window.Angle (potential S α p) z (1/128) T (Window.lossRate C γ)
  budget : Quiet.Budget (Window.table (potential S α p) z)
    (fun j => Drift.reading S α p j (Window.aperture z j)) T (Window.lossRate C γ) 1

theorem prepare (hν : IsFreeBoundaryState betaChi ν) (ha : α ∈ Ioo (0:ℝ) (1/64)) :
    ∃ p₀ M : ℝ, p₀ ∈ Ioc (0:ℝ) (1/384) ∧ 0 ≤ M ∧
      ∀ p ∈ Ioc (0:ℝ) p₀, ∀ {h₀ B : ℝ}, 0 < h₀ → 0 ≤ B →
        Lower.Rows (entropy ν) α p M B (Lower.Schedules α h₀) →
        (∀ᶠ x in atBot, Fixed.Cost (entropy ν) p x) →
        ∀ z : ℝ, exp z ≤ 1/32 → ∃ T C γ, Ready (entropy ν) α p z T C γ := by
  obtain ⟨u,M,hu,hm,h⟩ := Drift.transport hν ha.1 ha.2
  obtain ⟨v,hv,_,hf⟩ := Fixed.table_of_cost hν ha
  refine ⟨min u v,M,⟨lt_min hu.1 hv,(min_le_left _ _).trans hu.2⟩,hm,?_⟩
  intro p hp h₀ B hh hB hr hcost z hz
  obtain ⟨hpu,hpv⟩ := le_min_iff.mp hp.2
  obtain ⟨T,C,γ,ht,hC,hγ,hang,hb⟩ :=
    h p ⟨hp.1,hpu⟩ (Lower.of_schedules hν ha hh hB hr) z hz
  exact ⟨T,C,γ,ha,⟨hp.1,hpu.trans hu.2⟩,hz,ht,hC,hγ,hf p ⟨hp.1,hpv⟩ hcost z,hang,hb⟩

theorem Ready.calm {S : Finset Sweep.Site → ℝ} (h : Ready S α p z T C γ)
    (hk : Tendsto k atTop atTop) (ht : Tendsto t atTop atTop)
    (hlate : ∀ᶠ i in atTop, T (k i) + 2 * Quiet.width 2048 (k i) ≤ t i)
    (hflat : Window.Flat (Window.table (potential S α p) z ∘ k)
      (Quiet.width 2048 ∘ k) t q) :
    Recovery.Calm S α p z γ t :=
  Recovery.calm h.alpha.1 h.alpha.2 h.power h.size h.cost h.rate.1 h.rate.2
    h.angle h.budget le_rfl hk ht hlate hflat

/-- One actual magnetic cluster law, with the calibrated bounds on
its realizing sequence of real spacings. -/
theorem Ready.probe {S : LatticeFamily} {g : RealTest}
    (h : Ready (entropy ν) α p z T C γ) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hg : g ≠ 0) :
    ∃ P ∈ clusterLaws ν S g, ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧
      Tendsto (law ν S (probeUnit ν S g) ∘ Selection.Speed.spacing ∘ t) atTop (𝓝 P) ∧
      Recovery.Calm (entropy ν) α p z γ t := by
  have hy := probe_trajectory hν hS hg
  obtain ⟨hm,hb⟩ := Quiet.tables h.angle h.rate.1 (D := 2048) (by norm_num) (by norm_num)
  obtain ⟨P,k,t,q,hk,ht,hl,hf,hP⟩ := Quiet.centres_nonempty hy h.bounded hm hb
  exact ⟨P,(hy.mem P).mpr ⟨t,ht,hP⟩,t,ht,hP,h.calm hk ht hl hf⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time
end
