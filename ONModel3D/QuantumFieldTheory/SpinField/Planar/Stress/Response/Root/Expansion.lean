module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Net

/-! The linear part of each root expansion is exactly the contraction
with the physical tensor. No additional cubic projection or unknown
scalar occurs in this identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root

open Critical Filter MeasureTheory QFTInfra.Foundation
open NonGaussian Mesh
open scoped Topology
open Grid (Marks)
open Scaling


variable {ν : Grid.Law} {k n : ℕ} {h A : ℝ} {u : Test}

/-- The physical coefficient at one root. -/
def linearArray (ν : Grid.Law) (W : Grid.Window) (H : Marks) (k : ℕ)
    (A : ℝ) (u : Test) (h : ℝ) (n : ℕ) (x : Site) : Observable :=
  fun σ => contraction (Stress.strain (velocity u.stream) (position (mesh n) x))
    (Mesh.physical (Grid.Net.reading W ν H k) (fun _ => h) A n σ)

theorem full_expansion (hν : IsFreeBoundaryState betaChi ν)
    (W : Grid.Window) (H : Marks) (hk : 4 ≤ (k : ℝ)) (hn : 0 < n)
    (hh : 0 < h) (hℓ : 4 ≤ n * h) (hM : 1 ≤ depth A h) (hs : 2 * (h * depth A h) ≤ 1/4)
    (u : Test) (x : Site) :
    full ν W H k n h (depth A h) u x =
      linearArray ν W H k A u h n x +
      correctionArray ν W H k A u Flux.quadratic h n x +
      correctionArray ν W H k A u Flux.remainder h n x := by
  let o := position (mesh n) x
  have hp := Grid.Net.valid_plan W H hν hk hℓ hM
  have hB : 1 ≤ max 2 (Grid.Net.variancePrice W k) :=
    (by norm_num : (1:ℝ) ≤ 2).trans (le_max_left _ _)
  have he := raw_expansion hp (Signal.rate_pos _) hB hM hh
    (measurable_displacement H n) (displacement_le H hn hℓ) hs u (n*h) ((k:ℝ)^3) o
  dsimp only at he
  unfold full
  dsimp only
  rw [he, smul_add, smul_add]
  congr 2
  funext σ
  rw [linearArray, Mesh.physical, contraction_smul_right]
  exact congrArg ((n:ℝ)^3 * ·)
    (contraction_net hν W H hk hℓ hM (strain_symm _ o) (velocity_trace u.stream o) σ).symm

theorem strain_inactive (R : Local.Region u) {o : Point 2} (ho : o ∉ R.carrier) :
    Stress.strain (velocity u.stream) o = 0 := by
  obtain ⟨a, h⟩ := R.flat o ho
  have he := h o (by simpa only [sub_self, norm_zero] using R.pos.le)
  have hd (i : Fin 3) : fderiv ℝ (velocity u.stream i) o = 0 := by
    have h' : ⇑(velocity u.stream i) =ᶠ[𝓝 o] fun _ => a i :=
      he.mono fun _ hy => congrFun hy i
    rw [h'.fderiv_eq, fderiv_const_apply]
  ext i j
  simp only [Stress.strain, Matrix.of_apply, hd, zero_apply, add_zero,
    zero_div, Matrix.zero_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root
end
