module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Limit.Root

/-! Keep the root estimates for the same Gaussian trajectory used in the speed bound. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special

open Critical NonGaussian Filter MeasureTheory
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Nets
open Selection Selection.Observation.Estimate
open Selection.Observation.Estimate.Discrete.Change
open Selection.Observation.Estimate.Discrete.Change.Rigid
open Discrete.Change.Coarse (trajectory)
open Ward.Radial

variable {ν : Grid.Law}

theorem full (hν : IsFreeBoundaryState betaChi ν) :
    ∃ (α γ D a : ℝ) (P : ℕ → ℝ), 0 < α ∧ α < 1 ∧ 0 < γ ∧ γ ≤ 1 ∧
      0 < D ∧ 0 < a ∧ (∀ m, 1 ≤ P m) ∧
      (∃ b : ℝ, ∀ R ≥ b, ∀ N ≥ b, Rotation.Control ν R N) ∧ Nets.Planes ν α ∧
      ∀ᶠ k : ℕ in atTop, ∀ hk : 4 ≤ (k:ℝ),
        (∀ m, More.Uniform m ν (Grid.Window.standard k hk) k D a (P m)) ∧
        ∀ A κ ξ : ℝ, 0 < A → 1 < A*γ → Parameters α κ → κ*A*3 < 1 →
          0 < ξ → ξ < 1/200 * (α/20) * κ →
          let V := trajectory ν k hk D α κ A
          (∃ c H : ℝ, VaryRoot ν (Grid.gaussian ν k hk D) α κ A 2040 γ c H 37 ∧
            Discrete.Change.Uniform ν (Grid.gaussian ν k hk D) A 2040 γ c H 37) ∧
          Discrete.Common.TensorWindow V ξ ∧
          (∃ T : Equator.Peak.Wall.Template (Discrete.signal V), T.A = 3 ∧
            ∀ t, ∃ i, T.X t = Discrete.vector (Speed.spacing t) (V t) i) ∧
          ∃ K : ℝ, (∀ᶠ t₀ : ℝ in atTop, (∀ t ≥ t₀, Discrete.signal V t ≤ K) ∧
            (∀ t ≥ t₀, ∀ i j, IsBoundedObservable (fun σ => V t σ i j)) ∧
            Ward.ChangeBound V t₀ α κ ξ) ∧
          ∀ {S : LatticeFamily} {p : RealTest}, IsRawField S → p ≠ 0 →
            ∃ η > (0:ℝ), ∀ᶠ t₀ in atTop, ∀ ρ : ℝ, 0 ≤ ρ → ρ < η →
              ∀ β : ℝ, β < ξ → ∀ i : Separate.Test,
                Speed.Bound (Speed.exponential (Discrete.signal V) t₀ ρ) β
                  (measurement ν S p i ∘ Speed.spacing) := by
  obtain ⟨α,γ,D,a,P,c,hα,hα',hγ,hγ',hD,ha,hP,hc,hcontrol,hplanes,h⟩ := roots hν
  refine ⟨α,γ,D,a,P,hα,hα',hγ,hγ',hD,ha,hP,hcontrol,hplanes,?_⟩
  filter_upwards [h] with k he hk
  obtain ⟨hu,H,hH,hr⟩ := he hk
  refine ⟨hu,?_⟩
  intro A κ ξ hA hAγ hp hsize hξ hδ V
  obtain ⟨hv,hun⟩ := hr A κ hA hp hsize hAγ
  have hA₁ : 1 < A := hAγ.trans_le (mul_le_of_le_one_right hA.le hγ')
  have hδ₁ : 1/200 * (α/20) * κ < 1 := by
    linarith only [hp.alpha_le,mul_le_mul_of_nonneg_left hp.kappa_lt.le hp.alpha.le]
  have hξ₁ := hδ.trans hδ₁
  let W := Grid.Window.standard k hk
  let Y := Grid.heights k D
  have hC : (102:ℝ) ≤ 2040 := by norm_num
  obtain ⟨ht,K,hK⟩ := Discrete.Change.prices (W := W) (Y := Y) hν (nine hν)
    hk hA.le hC hAγ hc hH hp hξ hξ₁ hδ hv
  refine ⟨⟨c,H,hv,hun⟩,ht,Discrete.Change.Coarse.template hν hk D hp hA.le,K,hK,?_⟩
  intro S p hS hpos
  refine Discrete.Common.bounds hν (nine hν) hS hpos W Y hk hA.le hC hAγ hc hH hp
    hξ hδ hδ₁ hv ?_
  intro i hn _ h hh h₁ hi
  refine ⟨1,zero_lt_one,Discrete.Cover.Increment.circuit hν W Y
    hk hp hA.le hξ hξ₁ zero_lt_one hδ p i hn h hh h₁ hi ?_⟩
  intro m hm
  exact pointwise_of_measured hν W hk hcontrol hplanes hp hA₁ hsize ha (zero_lt_one.trans_le (hP m))
    (hu m) hξ hξ₁ zero_lt_one hδ ht hm
    (fun hn hh hℓ => kernel_sum hn hh ((by norm_num : (1:ℝ) ≤ 4).trans hℓ))
    (probe_estimated hν hp hξ hξ₁ zero_lt_one hδ hm 2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special
