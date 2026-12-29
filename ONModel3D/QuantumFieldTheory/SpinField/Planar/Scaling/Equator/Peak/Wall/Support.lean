module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Coarse.Template

/-! The tensor itself, before taking a discrete divergence, fits in
any prescribed fraction of the wall. All nine translated entries use
the same support and the same local moment bound. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall

open Critical NonGaussian Filter MeasureTheory
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Mesh.Grid (Law)
open Selection.Observation.Estimate.Discrete
open Selection.Observation.Estimate.Discrete.Change.Coarse (trajectory)

variable {ν : Law} {α κ A ρ : ℝ} {k : ℕ}

/-- Fixed fractions may be taken arbitrarily small, with no change
of the magnetic table. The extra lattice step pays for the derivative. -/
theorem trajectory_local_ratio (hν : IsFreeBoundaryState betaChi ν)
    (hk : 4 ≤ (k:ℝ)) (D : ℝ) (hp : Parameters α κ) (hA : 0 ≤ A) (hρ : 0 < ρ) :
    let V := trajectory ν k hk D α κ A
    ∀ᶠ t in atTop, ∃ r B, Local ν (V t) r B ∧ r+1 ≤ initial ρ t ∧
      ∀ i j, IsBoundedObservable (fun σ => V t σ i j) := by
  let g := reportScale α κ
  let h := reportScale_bound hp.alpha hp.kappa
  have hC : (0:ℝ) < 102 := by norm_num
  intro V
  filter_upwards [tendsto_terminal.eventually (hp.length.eventually_ge_atTop 4),
    tendsto_terminal.eventually (h.radius_fits hC hA hp.length 3 hρ),
    tendsto_terminal.eventually ((h.tendsto_radius hC hA hp.length).eventually_ge_atTop 1)]
    with t hℓ hf hr
  have hg := reportScale_pos α κ (terminal t)
  have h₁ := reportScale_le_one α κ (terminal t)
  have hm := depth_one hA hg h₁
  let W := Grid.Window.standard k hk
  let H := Grid.heights k D
  have hx := Change.sample_local hν W H hk hℓ hm (le_refl 102)
  have hy := Change.sample_translates hν W H hk hℓ hm (le_refl 102)
  let r := reportRadius g 102 A (terminal t)
  have hrad : Change.radius g (terminal t) ≤ r :=
    Change.radius_le hm hg h₁ (by norm_num : (1:ℝ) ≤ 102)
  refine ⟨r + Change.radius g (terminal t),_,hy.smooth_local hx _,?_,
    fun i j => (hy.average _ i j).bounded⟩
  unfold initial
  unfold r g at hrad ⊢
  omega

theorem trajectory_local (hν : IsFreeBoundaryState betaChi ν)
    (hk : 4 ≤ (k:ℝ)) (D : ℝ) (hp : Parameters α κ) (hA : 0 ≤ A) :
    let V := trajectory ν k hk D α κ A
    ∀ᶠ t in atTop, ∃ r B, Local ν (V t) r B ∧ r+1 ≤ terminal t ∧
      ∀ i j, IsBoundedObservable (fun σ => V t σ i j) := by
  simpa only [initial,one_mul,Nat.floor_natCast] using
    trajectory_local_ratio hν hk D hp hA one_pos

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall
