module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Shell.Result

/-! The report identity for a fixed number of separated spin marks. Every
mark moves with its own constant velocity, and the velocity of the
reports is a fixed smooth stream. The error beats every power of the
report width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Law

open Critical NonGaussian MeasureTheory QFTInfra.Foundation Filter
open Stress.Fixed (Observable)
open Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh
open Response (mesh mesh_val)
open Equator.Trace.Source.Local.Report.External
open Equator.Trace.Source.Local.Report.External.Shell
open Selection.Observation.Estimate.Discrete.Common
open Selection.Observation.Estimate.Discrete.Common.Stokes (probe full)
open Selection.Observation.Estimate.Discrete.Change
open Selection.Observation.Estimate.Ward.Detector (point)
open Mesh.Root (Nets)
open scoped Topology

variable {ν : Grid.Law} {α κ A D β P : ℝ} {k m : ℕ}

/-- The full report response on the root cells `R`. -/
def answer (ν : Grid.Law) (W : Grid.Window) (H : Grid.Marks) (k n : ℕ) (A h : ℝ)
    (z : Spacing → Spacing) (l : Fin m → Fin 2) (x : Fin m → Site)
    (B : Stokes.Potential) (R : Finset Site) : ℝ :=
  (mesh n).val^3 * ∑ a ∈ R,
    Stokes.pairing ν (full ν W H k n h (depth A h) B a) a (probe z n h l x)

theorem motion (hν : IsFreeBoundaryState betaChi ν) (W : Grid.Window) (hk : 4 ≤ (k:ℝ))
    (hc : ∃ b : ℝ, ∀ R ≥ b, ∀ N ≥ b, Rotation.Control ν R N)
    (hr : Nets.Planes ν α) (hp : Parameters α κ) (hA : 1 < A) (hsize : κ*A*3 < 1)
    (hβ : 0 < β) (hP : 0 < P) (hu : Rigid.More.Uniform m ν W k D β P) (j : ℕ)
    {d K : ℝ} (hK : 0 < K) :
    ∀ᶠ n : ℕ in atTop,
      let h := reportScale α κ n
      let z := varianceUnit ν (Threshold.twoPoint_nonneg hν)
      ∀ {H : ℕ} {x : Fin m → Site} {v : Fin m → Point 2} {B : Stokes.Potential}
        {R : Finset Site}, 0 < (H:ℝ)/n → (H:ℝ)/n ≤ d →
        Region B (point (mesh n) ∘ x) v n (h * depth A h) R → R ⊆ box H →
        (∀ i, ‖point (mesh n) (x i)‖ ≤ (H:ℝ)/n) → Supported B ((H:ℝ)/n) →
        (∀ i j k, k ≤ 4 → ∀ y, ‖iteratedFDeriv ℝ k (B i j) y‖ ≤ K) → ∀ l : Fin m → Fin 2,
          |drift ν z n h (point (mesh n) ∘ x) v l -
            answer ν W (Grid.heights k D) k n A h z l x B R| ≤ h ^ j := by
  have h₀ := zero_lt_one.trans hA
  have hlarge := (tendsto_inv_nhdsGT_zero.comp (Shell.spacing hp)).eventually_ge_atTop d
  filter_upwards [equipped hν W hk hc hr hp hA hsize m, supply hk hp h₀ hu,
    Response.Root.eventual_scale h₀.le (Shell.spacing hp) hp.length,
    (Nets.depth_tendsto hp h₀).eventually (comparison hP hβ),
    (Shell.spacing hp).eventually (price_le W k m hA hβ hK j),hlarge]
      with n hq hsup hs hm ht hd
  intro h z H x v B R hpos hle hg hR hx ho hb l
  obtain ⟨N,hk',hD',hℓ,hcomp,he⟩ := hsup
  have hH : (H:ℝ)/n ≤ h⁻¹ := hle.trans hd
  have hq' : Equipped ν W z N.k m n h (depth A h) ((H:ℝ)/n) (Nets.angular n) (reportSize α n) := by
    rw [hk']
    exact hq _ hpos hH
  have hf := hm rfl hs rfl hℓ hcomp he hq' hg hR hx ho hK hb l
  unfold pairing at hf
  rw [hk',hD'] at hf
  refine hf.trans ?_
  have := ht (u := 1) hpos hH (reportScale_le_one ..)
  rwa [Real.one_rpow,mul_one] at this

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Law
end
