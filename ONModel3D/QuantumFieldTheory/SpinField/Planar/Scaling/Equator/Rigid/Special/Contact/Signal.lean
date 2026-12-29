module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Fraction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Support

/-! # A finite sum of vector predictions at a fixed wall fraction -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Hole

open Critical NonGaussian Filter Stress.Fixed Stress.Fixed.Construction
open Selection Selection.Observation.Estimate
open Discrete (Raw vector signal)
open Discrete.Change.Coarse (trajectory)
open Speed (spacing)
open Peak.Wall
open scoped Topology

variable {ν : Mesh.Grid.Law} {k : ℕ} {α κ A ξ t₀ K : ℝ}

def noise (V : ℝ → Raw) (ρ t : ℝ) :=
  ∑ j, prediction (vector (spacing t) (V t) j) (initial ρ t)

theorem noise_nonneg (V : ℝ → Raw) (ρ t : ℝ) : 0 ≤ noise V ρ t :=
  Finset.sum_nonneg fun _ _ => prediction_nonneg ..

theorem force_fraction (hν : IsFreeBoundaryState betaChi ν) (hk : 4 ≤ (k:ℝ))
    (D : ℝ) (hp : Mesh.Parameters α κ) (hA : 0 ≤ A) (ρ : ℝ) (hρ : 0 < ρ) :
    let V := trajectory ν k hk D α κ A
    ∀ᶠ t in atTop, (∃ r B, Mesh.Local ν (V t) r B) ∧
      (∀ j, IsBoundedObservable (vector (spacing t) (V t) j)) ∧
      (∀ j, DependsOn (vector (spacing t) (V t) j) (box (initial ρ t) : Set Site)) ∧
      (∀ j, prediction (vector (spacing t) (V t) j) (initial ρ t) ≤ noise V ρ t) := by
  intro V
  filter_upwards [trajectory_local_ratio hν hk D hp hA hρ] with t ht
  obtain ⟨r,B,hU,hr,hb⟩ := ht
  exact ⟨⟨r,B,hU⟩,Discrete.bounded_vector hb _,
    fun j => ((Discrete.local_vector hν hU _ j).enlarge hr).dependsOn,
    fun j => Finset.single_le_sum (f := fun i =>
      prediction (vector (spacing t) (V t) i) (initial ρ t))
      (fun _ _ => prediction_nonneg ..) (Finset.mem_univ j)⟩

theorem quiet (hν : IsFreeBoundaryState betaChi ν) (hk : 4 ≤ (k:ℝ))
    (D : ℝ) (hp : Mesh.Parameters α κ) (hA : 0 ≤ A)
    {T : Template (signal (trajectory ν k hk D α κ A))}
    (hw : Table (trajectory ν k hk D α κ A) T α κ ξ t₀ K) {t : ℕ → ℝ}
    (ht : Tendsto t atTop atTop)
    (hv : ∀ u : ℝ, Tendsto (fun i => signal (trajectory ν k hk D α κ A) (t i+u)) atTop (𝓝 0))
    (ρ : ℝ) (hρ : 0 < ρ) :
    Tendsto (fun i => noise (trajectory ν k hk D α κ A) ρ (t i)) atTop (𝓝 0) := by
  have h := tendsto_finsetSum Finset.univ fun (j : Fin 3) _ =>
    hw.fixed_fraction ht hv ρ hρ j (fun s hs =>
      (force_fraction hν hk D hp hA s hs).mono fun _ e => e.2.2.1 j)
  simpa only [noise,Finset.sum_const_zero] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Hole
end
