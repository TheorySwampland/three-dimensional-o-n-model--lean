module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Shell.Result

/-! The finite shell comparison for marked sites moving independently. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special

open Critical NonGaussian Filter QFTInfra.Foundation
open Stress.Fixed.Construction
open Mesh
open Mesh.Root (Nets)
open Response (mesh mesh_val)
open Trace.Source.Local.Report
open Trace.Source.Local.Report.External
open Trace.Source.Local.Report.External.Shell
open Selection
open Selection.Observation.Estimate
open Selection.Observation.Estimate.Discrete.Common
open Selection.Observation.Estimate.Ward
open Selection.Observation.Estimate.Ward.Detector (point)

variable {ν : Grid.Law} {α κ A D β P : ℝ} {k m : ℕ}

theorem translated (hν : IsFreeBoundaryState betaChi ν) (W : Grid.Window) (hk : 4 ≤ (k:ℝ))
    (hc : ∃ b : ℝ, ∀ R ≥ b, ∀ N ≥ b, Rotation.Control ν R N)
    (hr : Nets.Planes ν α) (hp : Parameters α κ) (hA : 1 < A) (hsize : κ*A*3 < 1)
    (hβ : 0 < β) (hP : 0 < P) (hu : Discrete.Change.Rigid.More.Uniform m ν W k D β P) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let h := reportScale α κ n
      let z := varianceUnit ν (Threshold.twoPoint_nonneg hν)
      ∀ {r M : ℕ} {u : ℝ} {x : Fin m → Site} {v : Fin m → Point 2} {B : Stokes.Potential},
        0 < (mesh n).val * M → (mesh n).val * M ≤ h⁻¹ → h ≤ u →
        Probe n r M (h * depth A h) u x v B → ∀ l : Fin m → Fin 2,
          |drift ν z n h (point (mesh n) ∘ x) v l -
            Radial.response ν W (Grid.heights k D) k n A h z l x M r B| ≤ h ^ j := by
  have h₀ := zero_lt_one.trans hA
  filter_upwards [equipped hν W hk hc hr hp hA hsize m, supply hk hp h₀ hu,
    Response.Root.eventual_scale h₀.le (spacing hp) hp.length,
    (Nets.depth_tendsto hp h₀).eventually (comparison hP hβ),
    (spacing hp).eventually (price_le W k m hA hβ (Stream.cost_pos m) j)]
      with n hq hsup hs hm ht
  intro h z r M u x v B hd hd' h₁ e l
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
  unfold External.pairing at hf
  rw [hk',hD'] at hf
  exact hf.trans (ht hd hd' h₁)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special
