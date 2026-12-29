module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Physical.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Alignment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Fixed

/-! The physical angular sum has the quiet-window value for every
smooth positive joint weight. All of its entries refer to the same
vacuum, selected before the time cut and angular mesh. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical

open Set Filter MeasureTheory StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Pulse
open UniqueCFT.Geometry.Wedge (Net)
open UniqueCFT.Modular.Inclusion (Ground)
open NonGaussian (betaChi)
open Plane (entropy)
open Loop Loop.Time Loop.Time.Recovery
open Window (table ReadingLimit)
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {Ω : H} {P : Net H}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {t : ℕ → ℝ}
    {α p z γ q : ℝ} {η : ℝ × ℝ → ℝ}

theorem Observation.vacuum_limit (o : Observation ν Ω P t)
    (h : Calm (entropy ν) α p z γ t)
    (hq : ReadingLimit (table (potential (entropy ν) α p) z) t 0 q)
    (hw : Weight η) (hn : 0 ≤ η) (hs : tsupport η ⊆ patch) :
    let J := poleValue Ω (planeNet P)
    let K := increment Ω (planeNet P)
    (∀ᶠ m in atTop, Integrable (vacuum J K η m)) ∧
      Tendsto (fun m => ∫ x, vacuum J K η m x) atTop (𝓝 (2*q)) := by
  obtain ⟨n,hp⟩ := Probe.positive_mass
  have ht := o.transfer hw hn hs zero_le_one hp
  exact ht.vacuum_limit (v := fun _ => q) (Plane.strip o.state) hs
    (plane_costs o.state h hw hn hs one_pos n) hp
    (plane_aligned o.state h hq hw hn hs one_pos n) tendsto_const_nhds

theorem vacuum_limit {G : Ground H} {U : Ultrafilter ℕ}
    {V : Filter Light.Index} [V.NeBot] {k : ℕ → ℕ} {L : ℕ → ℝ} {C : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (g : Lower.Source G t V)
    (hU : (U : Filter ℕ) ≤ atTop) (hV : V ≤ Light.mesh U)
    (hd : ∀ s : ℝ, 0 < s →
      PlanarMap G.vacuum (planeNet G.net) (planeNet G.net) (fun x => s • x))
    (h : Ready (entropy ν) α p z L C γ)
    (hk : Tendsto k atTop atTop) (ht : Tendsto t atTop atTop)
    (hl : ∀ᶠ i in atTop, L (k i) + 2 * width 2048 (k i) ≤ t i)
    (hf : Window.Flat (table (potential (entropy ν) α p) z ∘ k) (width 2048 ∘ k) t q)
    (hw : Weight η) (hn : 0 ≤ η) (hs : tsupport η ⊆ patch) :
    let J := poleValue G.vacuum (planeNet G.net)
    let K := increment G.vacuum (planeNet G.net)
    (∀ᶠ m in atTop, Integrable (vacuum J K η m)) ∧
      Tendsto (fun m => ∫ x, vacuum J K η m x) atTop (𝓝 (2*q)) := by
  obtain ⟨j,hj,o⟩ := observe hν g hU hV ht hd
  have a := hj.tendsto_atTop
  exact o.vacuum_limit (h.calm (hk.comp a) (ht.comp a) (a.eventually hl) (hf.comp a))
    (flat_reading h (hk.comp a) (a.eventually hl) (hf.comp a)) hw hn hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical
