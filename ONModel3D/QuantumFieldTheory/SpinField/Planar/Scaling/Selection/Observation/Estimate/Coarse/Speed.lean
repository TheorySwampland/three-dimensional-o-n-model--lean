module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Coarse.Template
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Speed

/-! # The free wall observation and velocity of all measured words -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change.Coarse

open Critical NonGaussian Filter MeasureTheory
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Nets
open scoped Topology
open Displacement (NineStep)
open Equator.Peak.Wall (terminal)
open Speed (spacing)
open Ward.Blur (CircuitBound)

variable {ν : Grid.Law} {S : LatticeFamily} {p : RealTest}
    {D α γ κ A ξ c H : ℝ} {k : ℕ}

/-- The remaining signed Ward calculation uses the unaveraged sample.
Each word is allowed its own smoothing power. -/
def Circuit (ν : Grid.Law) (p : RealTest) (k : ℕ) (hk : 4 ≤ (k:ℝ))
    (D α κ A ξ : ℝ) : Prop :=
  ∀ (i : Separate.Test), 0 < i.n →
    (∀ j, Even (Finset.univ.filter fun l => i.l l = j).card) →
    ∀ h, 0 < h → h ≤ 1 → Cover.FixedRadius ν i h → ∃ σ, 0 < σ ∧
      CircuitBound ν (fun t => Construction.Mesh.sample
        (Grid.gaussian ν k hk D) (reportScale α κ) A (terminal t)) p i h ξ σ

/-- A single choice of tensor supplies both the speed bound and the
free wall observations required by the peak argument. -/
theorem tested (hν : IsFreeBoundaryState betaChi ν) (hn : NineStep hν)
    (hS : IsRawField S) (hp : p ≠ 0) (hk : 4 ≤ (k:ℝ)) (hA : 0 < A) (hγ : 1 < A*γ)
    (hc : 0 < c) (hH : 0 < H) (hκ : Parameters α κ) (hξ : 0 < ξ)
    (hδ : ξ < 1/200 * (α/20) * κ)
    (hr : VaryRoot ν (Grid.gaussian ν k hk D) α κ A 2040 γ c H 37)
    (hw : Circuit ν p k hk D α κ A ξ) :
    let V := trajectory ν k hk D α κ A
    (∃ T : Equator.Peak.Wall.Template (signal V), T.A = 3 ∧
      ∀ t, ∃ i, T.X t = vector (spacing t) (V t) i) ∧
    ∃ K η : ℝ, 0 < η ∧ ∀ᶠ t₀ in atTop,
      (∀ t ≥ t₀, signal V t ≤ K) ∧ ∀ ρ : ℝ, 0 ≤ ρ → ρ < η →
        ∀ β : ℝ, β < ξ → ∀ i : Separate.Test,
          Speed.Bound (Speed.exponential (signal V) t₀ ρ) β
            (fun t => Separate.read i (law ν S (probeUnit ν S p) (spacing t))) := by
  let W := Grid.Window.standard k hk
  let Y := Grid.heights k D
  have hC : (102:ℝ) ≤ 2040 := by norm_num
  have hδ₁ : 1/200 * (α/20) * κ < 1 := by
    linarith only [hκ.alpha_le,mul_le_mul_of_nonneg_left hκ.kappa_lt.le hκ.alpha.le]
  obtain ⟨_,K,hK⟩ := Change.prices (W := W) (Y := Y) hν hn hk hA.le hC hγ hc hH hκ
    hξ (hδ.trans hδ₁) hδ hr
  obtain ⟨η,hη,hb⟩ := Common.bounds hν hn hS hp W Y hk hA.le hC hγ hc hH hκ hξ hδ hδ₁ hr hw
  refine ⟨template hν hk D hκ hA.le,K,η,hη,?_⟩
  exact (hK.and hb).mono fun _ h => ⟨h.1.1,h.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change.Coarse
end
