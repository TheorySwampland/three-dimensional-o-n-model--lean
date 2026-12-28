module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Blur.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Blur.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! One starting time and decay interval work for every separated
word. The remaining signed circuit is tested against the original
Gaussian mesh sample, before the radius average. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common

open Critical NonGaussian Filter Cover Stress.Fixed
open Speed (spacing)
open Ward.Blur (CircuitBound)
open Equator.Peak.Wall (terminal)
open Construction (reportScale)
open Construction.Displacement (NineStep)
open Construction.Mesh (Parameters)

variable {ν : Law} {S : LatticeFamily} {p : RealTest}
    {k : ℕ} {α A ξ d C γ c R v : ℝ}

theorem bounds (hν : IsFreeBoundaryState betaChi ν) (hnine : NineStep hν)
    (hS : IsRawField S) (hp : p ≠ 0)
    (W : Construction.Mesh.Grid.Window) (H : Construction.Mesh.Grid.Marks)
    (hk : 4 ≤ (k:ℝ)) (hA : 0 ≤ A) (hC : 102 ≤ C) (hγ : 1 < A*γ)
    (hc : 0 < c) (hR : 0 < R) (hq : Parameters α d)
    (hξ : 0 < ξ) (hδ : ξ < 1/200 * (α/20) * d) (hδ₁ : 1/200 * (α/20) * d < 1)
    (hr : Change.VaryRoot ν (Construction.Mesh.Grid.Net.reading W ν H k) α d A C γ c R v)
    (hw : ∀ (i : Separate.Test), 0 < i.n →
      (∀ j, Even (Finset.univ.filter fun l => i.l l = j).card) →
      ∀ h, 0 < h → h ≤ 1 → FixedRadius ν i h → ∃ σ, 0 < σ ∧
        CircuitBound ν (fun t => Construction.Mesh.sample
          (Construction.Mesh.Grid.Net.reading W ν H k) (reportScale α d) A (terminal t))
            p i h ξ σ) :
    let U := fun t => Change.reading (Construction.Mesh.Grid.Net.reading W ν H k)
      (reportScale α d) A (terminal t)
    ∃ η > (0:ℝ), ∀ᶠ t₀ in atTop, ∀ ρ : ℝ, 0 ≤ ρ → ρ < η →
      ∀ β : ℝ, β < ξ → ∀ i : Separate.Test,
        Speed.Bound (Speed.exponential (signal U) t₀ ρ) β
          (fun t => Separate.read i (law ν S (probeUnit ν S p) (spacing t))) := by
  intro U
  have hξ₁ := hδ.trans hδ₁
  obtain ⟨hT,K,hK⟩ := Change.prices hν hnine hk hA hC hγ hc hR hq hξ hξ₁ hδ hr
  obtain ⟨η,hη,hs⟩ := mesh hν W H hk hq hA hξ hξ₁ hδ hT
  obtain ⟨μ,M,hμ,hM,hm⟩ := (Current.Twist.contact_bounds hν).charge
  refine ⟨η,hη,?_⟩
  filter_upwards [hK] with t₀ ht ρ hρ hρ' β hβξ
  refine Ward.Blur.bounds_of_mesh hν hS hp hμ hM (Eventually.of_forall fun j => hm (2^j))
    hρ hq.alpha hq.kappa hξ hδ hδ₁ hβξ ht.1 ht.2.1 ht.2.2 ?_
  intro i hn he h hh hu hi
  obtain ⟨σ,hσ,hcircuit⟩ := hw i hn he h hh hu hi
  exact ⟨σ,hσ,Ward.Blur.net hν W H hk hq hA hδ hi hh hu hξ hξ₁ hσ hcircuit,
    hs hρ' hn hh hu hi hσ⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common
