module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Coarse.Gaussian
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Net
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Signal

/-! # A three-component free wall template for the measured Gaussian grid -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change.Coarse

open Critical NonGaussian Filter MeasureTheory
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Nets
open scoped Topology
open Equator.Peak.Wall (terminal tendsto_terminal)
open Speed (spacing)

variable {ν : Grid.Law} {α κ A : ℝ} {k : ℕ}

/-- Use the integer terminal wall to choose the mesh, retaining the
real physical spacing in the probe and divergence. -/
def trajectory (ν : Grid.Law) (k : ℕ) (hk : 4 ≤ (k:ℝ)) (D α κ A : ℝ) : ℝ → Raw :=
  fun t => Change.reading (Grid.gaussian ν k hk D) (reportScale α κ) A (terminal t)

private theorem radius_bound {g : ℕ → ℝ} {n : ℕ} (ht : 0 < g n) (ht' : g n ≤ 1)
    (hℓ : 4 ≤ length g n) (hM : 1 ≤ depth A (g n)) :
    reportRadius g 102 A n + Change.radius g n ≤ reportRadius g 104 A n := by
  have hr : (Change.radius g n : ℝ) ≤ length g n :=
    (Nat.floor_le (by positivity : 0 ≤ (n:ℝ) * g n ^ 8)).trans
      (mul_le_mul_of_nonneg_left (pow_le_of_le_one ht.le ht' (by decide : 8 ≠ 0))
        (Nat.cast_nonneg n))
  have hx := le_mul_of_one_le_right (by positivity : 0 ≤ length g n) hM
  have h₁ := Nat.ceil_lt_add_one (by positivity : 0 ≤ 102 * length g n * depth A (g n))
  have h₂ := Nat.le_ceil (104 * length g n * depth A (g n))
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_add]
  exact (by linarith only [hℓ,hx,h₁,hr] :
    (⌈102 * length g n * depth A (g n)⌉₊:ℝ) + Change.radius g n ≤
      104 * length g n * depth A (g n)).trans h₂

theorem template (hν : IsFreeBoundaryState betaChi ν)
    (hk : 4 ≤ (k:ℝ)) (D : ℝ) (hp : Parameters α κ) (hA : 0 ≤ A) :
    let V := trajectory ν k hk D α κ A
    ∃ T : Equator.Peak.Wall.Template (signal V), T.A = 3 ∧
      ∀ t, ∃ i, T.X t = vector (spacing t) (V t) i := by
  let W := Grid.Window.standard k hk
  let Y := Grid.heights k D
  let g := reportScale α κ
  let B := fun n => Grid.entryPrice W k 2 * (length g n)⁻¹^3 * depth A (g n)^(24:ℝ)
  let V := trajectory ν k hk D α κ A
  have ht : ∀ᶠ t in atTop,
      Local ν (V t) (reportRadius g 104 A (terminal t)) (B (terminal t)) ∧
      ∀ i j, IsBoundedObservable (fun σ => V t σ i j) := by
    filter_upwards [tendsto_terminal.eventually (hp.length.eventually_ge_atTop 4)] with t hℓ
    have h₀ := reportScale_pos α κ (terminal t)
    have h₁ := reportScale_le_one α κ (terminal t)
    have hM := depth_one hA h₀ h₁
    have hx := sample_local hν W Y hk hℓ hM (le_refl 102)
    have hy := sample_translates hν W Y hk hℓ hM (le_refl 102)
    exact ⟨(hy.smooth_local hx _).enlarge (radius_bound h₀ h₁ hℓ hM),
      fun i j => (hy.average _ i j).bounded⟩
  exact Discrete.template (U := V) (B := B ∘ terminal) hν
    (reportScale_bound hp.alpha hp.kappa) (by norm_num : (0:ℝ) < 104) hA hp.length
    (ht.mono fun _ h => h.1) (ht.mono fun _ h => h.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change.Coarse
end
