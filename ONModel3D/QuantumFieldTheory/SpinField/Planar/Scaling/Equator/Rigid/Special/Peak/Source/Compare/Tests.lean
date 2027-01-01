module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Compare.Close
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Sampled.Outside
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Chart.Result
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The common magnetic table furnishes both the weak pair and its
measurable representation, while the scale ratios also control
the separated tail. Only physical estimates enter as premises. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Compare

open Real Filter Set Metric
open Critical NonGaussian Stress.Fixed
open Final (Scene Rates series)
open Peak Peak.Curvature
open scoped Topology

open Equator.Quiet.Profile.Insertion (Frame)
open Source.Lattice (probe Window)
open Sampled (Visit)
variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {s : Scene hν hS hp} {O V : Set (FieldLaw 2)} {r : Rates} {K : ℝ}

theorem represented {δ C : ℝ} (hr : s.Room r δ C) :
    ∀ {E : s.Correction} {z : ℕ → Sample} {u : Ultrafilter ℕ},
      Visit s E z u → ∀ q : Sampled.Choice s E z u,
        Lattice.Represented (Motion.unitField q.pair q.d) q.d := by
  intro E z u v q
  exact Representation.Chart.physical (q.route v hr) q.A (fun _ => rfl)
    v.scalar q.range.1 (v.bounded r) (q.turn v hr) (fun t _ h => q.move v hr t h 0 0)

theorem tests (ha : Final.Raw.Annulus s) (hn : Uniform s (CompactSensor s))
    (hc : Uniform s (CompactGate s)) : s.LocalTests := by
  obtain ⟨d₀,hd₀,h₀⟩ := Sampled.outside (S := S) (p := p) hν
  obtain ⟨d₁,hd₁,C₁,hC₁,O₁,ho₁,hf₁,h₁⟩ := wide ha
  obtain ⟨d₂,hd₂,C₂,hC₂,O₂,ho₂,hf₂,h₂⟩ := hn
  obtain ⟨d₃,hd₃,C₃,hC₃,O₃,ho₃,hf₃,h₃⟩ := hc
  let d := min d₀ (min d₁ (min d₂ d₃))
  let C := max C₁ (max C₂ C₃)
  have hd : d ∈ Ioc (0:ℝ) 1 :=
    ⟨lt_min hd₀.1 (lt_min hd₁.1 (lt_min hd₂.1 hd₃.1)),(min_le_left ..).trans hd₀.2⟩
  have hC : 1 ≤ C := hC₁.trans (le_max_left ..)
  refine ⟨d,hd,C,hC,fun r hr => ⟨O₁ ∩ O₂ ∩ O₃,(ho₁.inter ho₂).inter ho₃,
    subset_inter (subset_inter hf₁ hf₂) hf₃,?_⟩⟩
  intro V ho hv hV q E hb w γ G he
  have hs : q.Room r d C := hr
  refine Sampled.fit hd.2 hC hs (represented hs) (h₀ (min_le_left ..) hC hs) ?_ hb G he
  have hd' : d ≤ min d₁ (min d₂ d₃) := min_le_right ..
  have hC' : max C₂ C₃ ≤ C := le_max_right ..
  intro E₁ z₁ u₁ v₁
  exact close (ho := ho) (hv := hv) hr.sensor.1
    (h₁ r (weaken hr (hd'.trans (min_le_left ..)) (le_max_left ..)))
    (h₂ r (weaken hr (hd'.trans (min_le_of_right_le (min_le_left ..)))
      ((le_max_left ..).trans hC')))
    (h₃ r (weaken hr (hd'.trans (min_le_of_right_le (min_le_right ..)))
      ((le_max_right ..).trans hC'))) hV v₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Compare
end
