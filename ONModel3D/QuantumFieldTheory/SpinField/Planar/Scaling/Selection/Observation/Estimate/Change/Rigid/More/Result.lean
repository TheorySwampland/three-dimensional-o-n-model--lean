module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Rigid.More.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Coarse.Result

/-! # A common tensor template and separated-word estimates for every arity -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change.Rigid.More

open Critical NonGaussian Filter MeasureTheory
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Nets
open scoped Topology
open Coarse (trajectory Circuit)
open Displacement (NineStep)
open Equator.Peak.Wall (terminal)
open Speed (spacing)
open Ward.Blur (CircuitBound)

variable {ν : Grid.Law}

/-- The grid choice is independent of the raw-field implementation,
the normalizing probe and the separated word. Only the signed Ward
test below depends on the probe. -/
theorem prices (hν : IsFreeBoundaryState betaChi ν) (hn : NineStep hν)
    (ha : Equator.Window.Ramp.Shell.Average ν) :
    ∃ (α γ D a : ℝ) (P : ℕ → ℝ), 0 < α ∧ α < 1 ∧ 0 < γ ∧ γ ≤ 1 ∧
      0 < D ∧ 0 < a ∧ (∀ m, 1 ≤ P m) ∧
      (∃ b : ℝ, ∀ R ≥ b, ∀ N ≥ b, Rotation.Control ν R N) ∧ Planes ν α ∧
      ∀ᶠ k : ℕ in atTop, ∀ hk : 4 ≤ (k:ℝ),
        (∀ m, Uniform m ν (Grid.Window.standard k hk) k D a (P m)) ∧
        ∀ A κ ξ : ℝ, 0 < A → 1 < A*γ → Parameters α κ → κ*A*3 < 1 →
          0 < ξ → ξ < 1/200 * (α/20) * κ →
          let V := trajectory ν k hk D α κ A
          Common.TensorWindow V ξ ∧
          (∃ T : Equator.Peak.Wall.Template (signal V), T.A = 3 ∧
            ∀ t, ∃ i, T.X t = vector (spacing t) (V t) i) ∧
          ∃ K : ℝ, (∀ᶠ t₀ : ℝ in atTop, (∀ t ≥ t₀, signal V t ≤ K) ∧
            (∀ t ≥ t₀, ∀ i j, IsBoundedObservable (fun σ => V t σ i j)) ∧
            Ward.ChangeBound V t₀ α κ ξ) ∧
          ∀ {S : LatticeFamily} {p : RealTest}, IsRawField S → p ≠ 0 →
            Circuit ν p k hk D α κ A ξ →
            ∃ η > (0:ℝ), ∀ᶠ t₀ in atTop, ∀ ρ : ℝ, 0 ≤ ρ → ρ < η →
              ∀ β : ℝ, β < ξ → ∀ i : Separate.Test,
                Speed.Bound (Speed.exponential (signal V) t₀ ρ) β
                  (measurement ν S p i ∘ spacing) := by
  obtain ⟨α,γ,D,a,P,c,hα,hα',hγ,hγ',hD,h₁,hP,hc,hb,hp,h⟩ := family hν ha
  refine ⟨α,γ,D,a,P,hα,hα',hγ,hγ',hD,h₁,hP,hb,hp,?_⟩
  filter_upwards [h] with k hk' hk
  obtain ⟨hu,H,hH,hr⟩ := hk' hk
  refine ⟨hu,?_⟩
  intro A κ ξ hA hAγ hκ hsize hξ hδ
  have hδ₁ : 1/200 * (α/20) * κ < 1 := by
    linarith only [hκ.alpha_le,mul_le_mul_of_nonneg_left hκ.kappa_lt.le hκ.alpha.le]
  let W := Grid.Window.standard k hk
  let Y := Grid.heights k D
  have hC : (102:ℝ) ≤ 2040 := by norm_num
  have hv := hr A κ hA hκ hsize
  obtain ⟨ht,K,hK⟩ := Change.prices (W := W) (Y := Y) hν hn hk hA.le hC hAγ hc hH hκ
    hξ (hδ.trans hδ₁) hδ hv
  refine ⟨ht,Coarse.template hν hk D hκ hA.le,K,hK,?_⟩
  intro S p hS hpos hw
  exact Common.bounds hν hn hS hpos W Y hk hA.le hC hAγ hc hH hκ hξ hδ hδ₁ hv hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change.Rigid.More
end
