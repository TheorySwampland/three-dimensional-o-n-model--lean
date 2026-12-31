module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Grid.Compare
import Mathlib.Tactic.Linarith

/-! Uniformity in the marked location, potential and wall.
The region omits the flat part around the moving point. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport

open Critical NonGaussian Filter MeasureTheory StatisticalMechanics QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Mesh Response
open Mesh.Root (Nets)
open Response.Annulus (charge)
open Selection.Observation.Estimate.Discrete.Change
open Selection.Observation.Estimate.Discrete.Common
open Equator.Trace.Source.Local.Report
open Equator.Trace.Source.Local.Report.External
open Equator.Trace.Source.Local.Report.External.Shell (Panel Equipped)
open scoped Topology

variable {ν : Grid.Law} {α κ A D β P K : ℝ} {k n : ℕ}

theorem wall_motion (hν : IsFreeBoundaryState betaChi ν) (W : Grid.Window) (hk : 4 ≤ (k:ℝ))
    (hc : ∃ b : ℝ, ∀ R ≥ b, ∀ N ≥ b, Rotation.Control ν R N)
    (hr : Nets.Planes ν α) (hp : Parameters α κ) (hA : 1 < A) (hsize : κ*A*3 < 1)
    (hβ : 0 < β) (hP : 0 < P) (hu : Rigid.More.Uniform 1 ν W k D β P) (hK : 0 < K) :
    ∀ᶠ n : ℕ in atTop,
      let h := reportScale α κ n
      let M := depth A h
      let z := varianceUnit ν (Threshold.twoPoint_nonneg hν)
      ∀ {r : ℕ} {B : Stokes.Potential} {X : Observable} {R : Finset Site}
        {x v : Fin 1 → Point 2}, 16*n ≤ r → Supported B 2 →
        Region B x v n (h*M) R → R ⊆ box (3*n) → (∀ i, ‖x i‖ ≤ 3) →
        (∀ i j q, q ≤ 4 → ∀ y, ‖iteratedFDeriv ℝ q (B i j) y‖ ≤ K) →
        WallTest r X → Continuous X → ∀ l : Fin 1 → Fin 2,
        |drift ν z n h x v l X - (mesh n).val ^ 3 * ∑ a ∈ R,
          ∫ σ, Stokes.full ν W (Grid.heights k D) k n h M B a
            (QFTInfra.Lattice.MaximalCorrelation.translate a σ) *
              (X * product z (mesh n) h x l) σ ∂ν.toMeasure| ≤
          centerPrice W k 1 3 h K β M := by
  have h₀ := zero_lt_one.trans hA
  filter_upwards [Shell.equipped hν W hk hc hr hp hA hsize 1,Shell.supply hk hp h₀ hu,
    Response.Root.eventual_scale h₀.le (Shell.spacing hp) hp.length,
    (Nets.depth_tendsto hp h₀).eventually (comparison (ν := ν) hP hβ),
    (tendsto_inv_nhdsGT_zero.comp (Shell.spacing hp)).eventually_ge_atTop 3]
    with n hq hsup hs hm hd h M z r B X R x v hw ho hg hR hx ha hX ht l
  obtain ⟨N,hk',hD',hℓ,hcomp,he⟩ := hsup
  have hq' := hq 3 (by norm_num) hd
  rw [← hk'] at hq'
  have hf := hm rfl hs hw hℓ hcomp he hq' ho hg hR hx hK ha hX ht l
  unfold External.pairing at hf
  rwa [hk',hD'] at hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
