module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Smooth

/-! At a fixed mesh fraction, all sufficiently short secants fit inside
the reflection box while retaining the original network support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Grid hiding cost
open Selection.Observation.Estimate.Discrete
open Selection.Observation.Estimate.Discrete.Change
open scoped Topology

variable {ν : Grid.Law} {k : ℕ} {A ρ : ℝ}

theorem grid_local (hν : IsFreeBoundaryState betaChi ν) (W : Window) (H : Marks)
    (hk : 4 ≤ (k:ℝ)) (hA : 0 ≤ A) (hρ : 0 < ρ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop,
      let V := Net.reading W ν H k ((n:ℝ)*ε) (depth A ε)
      let q := Net.reach ((n:ℝ)*ε) (depth A ε)
      CubicTensor V ∧
      (∀ a b, IsBoundedObservable (fun σ => V σ a b)) ∧
      (∀ a b, DependsOn (fun σ => V σ a b) (box q : Set Site)) ∧
      q + ⌊h*n⌋₊ ≤ ⌊ρ*n⌋₊ := by
  filter_upwards [Smooth.layout hA hρ] with ε he
  filter_upwards [Response.Coarse.positive,mem_nhdsWithin_of_mem_nhds
    (ge_mem_nhds (half_pos hρ))] with h hh hu
  filter_upwards [he] with n hn
  intro V q
  obtain ⟨_,hℓ,hM,_,_,_,hq,_⟩ := hn
  have hc := (net_translates hν W H hk hℓ hM).original
  refine ⟨tensor_cubic _,fun i j => (hc i j).bounded,fun i j => (hc i j).support,?_⟩
  apply Nat.le_floor
  have hr := Nat.floor_le (mul_nonneg hh.le (Nat.cast_nonneg n))
  have hx : (q:ℝ) ≤ ρ/2*n :=
    (Nat.cast_le.mpr (Nat.le_of_succ_le hq)).trans
      (Nat.floor_le (mul_nonneg (half_pos hρ).le (Nat.cast_nonneg n)))
  rw [Nat.cast_add]
  exact (add_le_add hx (hr.trans (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg n)))).trans_eq
    (by rw [← add_mul,add_halves])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair
end
