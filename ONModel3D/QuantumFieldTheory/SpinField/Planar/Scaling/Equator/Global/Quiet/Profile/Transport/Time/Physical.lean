module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Time.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Curl.Result

/-! Actual averaged Gaussian tensors on the common lattice.
All three translations hold with the same mesoscopic error,
after the measured compact window has been fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Mesh Response
open Selection.Observation.Estimate.Discrete.Common
open Equator.Trace.Source.Local.Report.External
open Rigid.Special.WallFilter
open Selection.Network.Eliminate.Origin.Cap
open Selection.Observation.Estimate.Discrete (Raw)
open Selection.Observation.Estimate.Discrete
open Selection.Observation.Estimate.Discrete.Change.Coarse (trajectory)
open Equator.Peak.Wall (terminal tendsto_terminal)
open Selection.Speed (error)
open Real (exp log)
open Linear (Entries)
open scoped Topology

variable {i : Fin 3} {n : ℕ} {x : Point 2}
variable {ν : Grid.Law} {α κ A β P c C ρ D ξ K ε : ℝ} {k : ℕ} {V : ℝ → Raw}

open Mesh.Root (Nets)
variable {γ H b η c₀ C₀ : ℝ}

def TestedTranslation (ν : Grid.Law) (hν : IsFreeBoundaryState betaChi ν)
    (V : ℝ → Raw) (ξ K t : ℝ) :=
  ∀ i : Fin 3, ∀ v : ℝ, |v-t| ≤ t^ξ/2 →
    let n := terminal v
    let z := varianceUnit ν (Threshold.twoPoint_nonneg hν)
    ∀ {r : ℕ} {f : RealTest}, 16*n ≤ r → ∀ hf : HasCompactSupport ⇑f, Near f → ∀ d,
      prediction (offset ((stream i).read n (V t)) z n i d f hf 0) r ≤
        windowCost i f * error ξ t ^ K

theorem physical_translation (hν : IsFreeBoundaryState betaChi ν) (hk : 4 ≤ (k:ℝ))
    (hp : Parameters α κ) (hA : 1 < A) (hsize : κ*A*3 < 1)
    (hU : Change.Uniform ν (Grid.gaussian ν k hk D) A C γ c H b)
    (hroot : Change.VaryRoot ν (Grid.gaussian ν k hk D) α κ A C γ c H b)
    (hc : ∃ b : ℝ, ∀ R ≥ b, ∀ N ≥ b, Rotation.Control ν R N)
    (hr : Nets.Planes ν α) (hη : 0 < η) (hP : 0 < P)
    (hu : Change.Rigid.More.Uniform 1 ν (Grid.Window.standard k hk) k D η P)
    (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hρ : 1 < A*ρ) (hv : ReverseMoment ν ρ c₀ C₀)
    (hξ : 0 < ξ) (hξ' : ξ < 1) (hδ : ξ < 1/200 * (α/20) * κ)
    (hw : TensorWindow (trajectory ν k hk D α κ A) ξ) (hK : 0 < K) :
    ∀ᶠ t : ℝ in atTop, TestedTranslation ν hν (trajectory ν k hk D α κ A) ξ K t := by
  let V := trajectory ν k hk D α κ A
  have h₀ := (zero_lt_one.trans hA).le
  have hI : Change.Interval V α κ ξ :=
    Change.Uniform.interval (W := Grid.Window.standard k hk) (Y := Grid.heights k D)
      hν hk h₀ hp hξ hξ' hδ hU (hroot.fixed hp)
  have hb := tensor_local hν hk D hp h₀ hξ hδ
  unfold TestedTranslation
  refine eventually_all.mpr fun i => ?_
  obtain ⟨ε,hε,L,_,hl⟩ := (stream i).prediction hν (Grid.Window.standard k hk) hk
    hc hr hp hA hsize hη hP hu hc₀ hC₀ hρ hv
  exact (stream i).test hν hp hξ hξ' hδ hw hb
    ((stream i).move hν hp hξ hξ' hδ hI hb hε L (tendsto_terminal.eventually hl) hK) hK

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
