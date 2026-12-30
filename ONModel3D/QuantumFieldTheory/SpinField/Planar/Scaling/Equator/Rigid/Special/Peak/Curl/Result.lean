module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Curl.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Curl.Lattice.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Curl.Rate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The original vector on the common physical trajectory satisfies the
curl estimate on every wall of the entire moving interval. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter

open Critical NonGaussian Filter Set
open Stress.Fixed Stress.Fixed.Construction Mesh
open Selection Selection.Observation.Estimate Selection.Observation.Estimate.Discrete
open Discrete.Change.Coarse (trajectory)
open Equator.Peak.Wall (terminal tendsto_terminal)
open Speed (spacing error)
open Real (exp log)
open Linear (Entries)
open Equator.Peak.Curvature (scale)
open Equator.Peak.Wall (Table Template)
open Mesh.Root (Nets)

variable {ν : Grid.Law} {k : ℕ} {D α κ A ξ β t₀ K C γ c H b η P c₀ C₀ ρ J : ℝ}

/-- Every fixed exponential rate is available without changing the physical grid. -/
theorem initial_curl (hν : IsFreeBoundaryState betaChi ν) (hk : 4 ≤ (k:ℝ))
    (hp : Parameters α κ) (hA : 1 < A) (hsize : κ*A*3 < 1)
    (hU : Change.Uniform ν (Grid.gaussian ν k hk D) A C γ c H b)
    (hroot : Change.VaryRoot ν (Grid.gaussian ν k hk D) α κ A C γ c H b)
    (hc : ∃ b : ℝ, ∀ R ≥ b, ∀ N ≥ b, Rotation.Control ν R N)
    (hr : Nets.Planes ν α) (hη : 0 < η) (hP : 0 < P)
    (hu : Change.Rigid.More.Uniform 0 ν (Grid.Window.standard k hk) k D η P)
    (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hρ : 1 < A*ρ) (hv : ReverseMoment ν ρ c₀ C₀)
    {T : Template (signal (trajectory ν k hk D α κ A))}
    (h : Table (trajectory ν k hk D α κ A) T α κ ξ t₀ K) (hβξ : β + β < ξ) (hJ : 0 < J) :
    let V := trajectory ν k hk D α κ A
    ∀ᶠ t : ℝ in atTop, ∀ L R : ℝ,
      let M := scale β L R t
      ∀ u ∈ Icc (exp (-M)) (exp M),
        Curled (u * exp t) (vector (spacing t) (V t)) (exp (-(J*M))) := by
  intro V
  have h₀ := (zero_lt_one.trans hA).le
  have hI : Change.Interval V α κ ξ :=
    Change.Uniform.interval (W := Grid.Window.standard k hk) (Y := Grid.heights k D)
      hν hk h₀ hp h.power h.unit h.room hU (hroot.fixed hp)
  obtain ⟨ε,hε,B,_,h₁⟩ := Lattice.curled hν (Grid.Window.standard k hk) hk hc hr
    hp hA hsize hη hP hu hc₀ hC₀ hρ hv
  have ht : ∀ᶠ s : ℝ in atTop,
      Curled (exp s) (vector (spacing s) (V s)) (B * reportScale α κ (terminal s)^ε) := by
    filter_upwards [tendsto_terminal.eventually h₁] with s hs
    exact hs (exp s) (spacing s) rfl (by rw [spacing]; simp [Real.exp_neg])
  obtain ⟨F,_,δ,hδ,h₂⟩ := move_curl hI h.unit
    (tensor_local hν hk D hp h₀ h.power h.room) ht
  have hf := fast_curl hp h.power h.unit h.room hε hδ hJ h₂
  filter_upwards [hf,eventually_ge_atTop (1:ℝ)] with t hf' ht' L R M u hu'
  obtain ⟨he,hl⟩ := scale_window hβξ ht' hu'
  have hm : M ≤ t^ξ :=
    (min_le_left _ _).trans (Real.rpow_le_rpow_of_exponent_le ht' hβξ.le)
  intro f htest i j
  refine (hf' u he hl f htest i j).trans ?_
  rw [error,← Real.exp_mul,Real.exp_le_exp,neg_mul,mul_comm (t^ξ),neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left hm hJ.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter
