module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Shell.Supply
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Shell.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Radial.Response

/-! The signed finite-word Ward comparison on the prescribed
integer mesh. Its error absorbs any fixed inverse power of the
report fraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report.External

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed (Observable)
open Stress.Fixed.Construction
open Mesh Posterior
open Mesh.Chain (Jet Label translation)
open Selection.Observation.Estimate.Ward.Detector (marks picked translate_change)
open Response (mesh)

open Mesh.Root (Nets Trim)
open Response.Flux (Flat field)
open Response.Root (Contains localTable anchor_error)
open Selection.Observation.Estimate.Discrete.Common
open Stress (position)

namespace Shell

open Response
open Selection.Observation.Estimate.Discrete.Change
open Filter
open scoped Topology

variable {ν : Grid.Law} {α κ A D β P : ℝ} {k m : ℕ}

open Selection.Observation.Estimate.Ward
open Selection.Observation.Estimate.Ward.Detector (point)

theorem translated (hν : IsFreeBoundaryState betaChi ν) (W : Grid.Window) (hk : 4 ≤ (k:ℝ))
    (hc : ∃ b : ℝ, ∀ R ≥ b, ∀ N ≥ b, Rotation.Control ν R N)
    (hr : Nets.Planes ν α) (hp : Parameters α κ) (hA : 1 < A) (hsize : κ*A*3 < 1)
    (hβ : 0 < β) (hP : 0 < P) (hu : Rigid.More.Uniform m ν W k D β P) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let h := reportScale α κ n
      let z := varianceUnit ν (Threshold.twoPoint_nonneg hν)
      ∀ {r M : ℕ} {u : ℝ} {x : Fin m → Site} {B : Stokes.Potential},
        0 < (mesh n).val * M → (mesh n).val * M ≤ h⁻¹ → h ≤ u →
        Stream.Experiment n r M (h * depth A h) u x B → ∀ l : Fin m → Fin 2,
          |drift ν z n h (point (mesh n) ∘ x) (point (mesh n) ∘ x) l -
            Radial.response ν W (Grid.heights k D) k n A h z l x M r B| ≤ h ^ j := by
  have h₀ := zero_lt_one.trans hA
  filter_upwards [equipped hν W hk hc hr hp hA hsize m, supply hk hp h₀ hu,
    Response.Root.eventual_scale h₀.le (spacing hp) hp.length,
    (Nets.depth_tendsto hp h₀).eventually (comparison hP hβ),
    (spacing hp).eventually (price_le W k m hA hβ (Stream.cost_pos m) j)]
      with n hq hsup hs hm ht
  intro h z r M u x B hd hd' h₁ e l
  obtain ⟨N,hk',hD',hℓ,hcomp,he⟩ := hsup
  let d := (mesh n).val * M
  have heq : d = (M : ℝ) / n := by
    unfold d
    rw [mesh_val hs.positive, div_eq_mul_inv, mul_comm]
  have hq' : Equipped ν W z N.k m n h (depth A h) d (Nets.angular n) (reportSize α n) := by
    rw [hk']
    exact hq d hd hd'
  have hv := mul_pos (Stream.cost_pos m) (Real.rpow_pos_of_pos
    (hs.spacing.trans_le h₁) (-13:ℝ))
  have hf := hm rfl hs heq hℓ hcomp he hq' e.region
    (Stream.active_subset M r x) e.marked e.outer hv e.bound l
  unfold pairing at hf
  rw [hk',hD'] at hf
  exact hf.trans (ht hd hd' h₁)

end Shell

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report.External
end
