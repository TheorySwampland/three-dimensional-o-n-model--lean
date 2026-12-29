module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Ready
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Recovery.Straight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Cluster

/-! The lattice fixed-angle estimate leaves just a moving-radius test.
Choose the threshold before the probe and retain the whole time-zero
prediction on the very sequence selected by the quiet windows. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time

open Critical Filter MeasureTheory Real Set
open Plane (entropy)
open NonGaussian (betaChi)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {α p z C γ : ℝ} {T : ℕ → ℝ}

theorem prepare_of_motion (hν : IsFreeBoundaryState betaChi ν)
    (ha : α ∈ Ioo (0:ℝ) (1/64)) :
    ∃ p₀ M : ℝ, p₀ ∈ Ioc (0:ℝ) (1/384) ∧ 0 ≤ M ∧
      ∀ p ∈ Ioc (0:ℝ) p₀, Lower.Late (entropy ν) α p M →
      ∀ z : ℝ, exp z ≤ 1/32 → ∃ T C γ, Ready (entropy ν) α p z T C γ := by
  obtain ⟨u,M,hu,hm,h⟩ := Drift.transport hν ha.1 ha.2
  obtain ⟨v,hv,hf⟩ := Fixed.table_bound hν ha
  refine ⟨min u v,M,⟨lt_min hu.1 hv.1,(min_le_left _ _).trans hu.2⟩,hm,?_⟩
  intro p hp hl z hz
  obtain ⟨hpu,hpv⟩ := le_min_iff.mp hp.2
  obtain ⟨T,C,γ,ht,hC,hγ,hang,hb⟩ := h p ⟨hp.1,hpu⟩ hl z hz
  exact ⟨T,C,γ,ha,⟨hp.1,hpu.trans hu.2⟩,hz,ht,hC,hγ,hf p ⟨hp.1,hpv⟩ z,hang,hb⟩

open Planar.Recovery.Plane (Realization Transports face exists_realization)
open Planar.Recovery.Strong.Mesh (field)
open Selection.Letter.Packet.Field.Plane (zeroRecord)
open Selection.Speed (spacing)
local notation "Ξ" => Planar.Recovery.Block.Coupling.Space

theorem Ready.realize {S : LatticeFamily} {g : RealTest}
    (hr : Ready (entropy ν) α p z T C γ) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hg : g ≠ 0) :
    ∃ P ∈ clusterLaws ν S g, ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧
      Vanishing (spacing ∘ t) ∧
      Tendsto (law ν S (probeUnit ν S g) ∘ spacing ∘ t) atTop (𝓝 P) ∧
      Recovery.Calm (entropy ν) α p z γ t ∧
      (∀ L > (0:ℝ), ∀ a > (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ w in 𝓝[>] (0:ℝ), ∀ᶠ i in atTop,
        Probe.Turn.reading (entropy ν) L a w (t i) ≤ ε) ∧
      ∃ ρ : Measure Ξ, IsProbabilityMeasure ρ ∧
        ∃ (sample : ℕ → Ξ → SpinConfiguration 2) (G : Ξ → Field 2),
          Realization ρ ν.toMeasure P sample G (fun i => field S (probeUnit ν S g) (spacing (t i))) ∧
          Transports ρ ν.toMeasure P sample G (fun _ => face) zeroRecord := by
  obtain ⟨P,hP,t,ht,hl,hc⟩ := hr.probe hν hS hg
  have ha : Vanishing (spacing ∘ t) := tendsto_exp_neg_atTop_nhds_zero.comp ht
  have hn := (cluster_competes hν hS hg hP).1
  obtain ⟨ρ,hρ,sample,G,r⟩ := exists_realization (ν := ν) (z := probeUnit ν S g)
    (a := spacing ∘ t) hS hl
  exact ⟨P,hP,t,ht,ha,hl,hc,fun _ hL => hc.straight hν hL,ρ,hρ,sample,G,r,r.plane hν hS ha hl hn⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time
