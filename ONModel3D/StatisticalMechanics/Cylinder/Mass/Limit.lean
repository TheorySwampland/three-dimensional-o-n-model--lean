module

public import ONModel3D.StatisticalMechanics.Cylinder.Mass.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Mass.Fixed.Decay
public import ONModel3D.StatisticalMechanics.Cylinder.Mass.Fixed.Kernel
import ONModel3D.StatisticalMechanics.Susceptibility.Kernel.Cubic

/-! All three coordinate moments converge to the field stiffness at
fixed positive field. Coordinate symmetry is used only after passing
from the rectangular prism to the infinite lattice. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mass

open Filter
open FixedCenter.Large (prismMap)
open Stiffness.Slab (lift torusKernel fieldKernel fieldStiffness)
open scoped Topology

variable {N : ℕ+} {j : Fin N} {β h : ℝ}

theorem Fixed.coordinate (hN : 2 ≤ N.val) (hβ : 0 < β) (hj : j ≠ 0) (hh : 0 < h)
    (i : Fin 3) :
    (∑' x : Site, (x i : ℝ)^2 * fieldKernel β 0 j h x) =
      ∑' x : Site, (x 0 : ℝ)^2 * fieldKernel β 0 j h x := by
  let e : Site ≃ Site :=
    ⟨fun x => x ∘ Equiv.swap 0 i,fun x => x ∘ Equiv.swap 0 i,
      fun _ => funext fun _ => by simp,fun _ => funext fun _ => by simp⟩
  refine (tsum_congr ?_).trans (e.tsum_eq (fun x => (x 0 : ℝ)^2 * fieldKernel β 0 j h x))
  intro x
  change _ = (x (Equiv.swap 0 i 0) : ℝ)^2 * fieldKernel β 0 j h (x ∘ Equiv.swap 0 i)
  rw [Equiv.swap_apply_left,Susceptibility.Kernel.cubic hN hj.symm hβ hh]

theorem tendsto_moment (hN : 2 ≤ N.val) (hβ : 0 < β) (hj : j ≠ 0) (hh : 0 < h)
    (M : ℕ) [NeZero M] (i : Fin 3) :
    Tendsto (fun L : ℕ+ => moment L M j β h i) Shape.widths (𝓝 (fieldStiffness β 0 j h)) := by
  obtain ⟨b,hs,hn,hb⟩ := Fixed.majorant hj hβ hh
  rw [fieldStiffness,← Fixed.coordinate hN hβ hj hh i]
  refine (Fixed.dominated M (F := fun L z =>
    (lift z i : ℝ)^2 * torusKernel 0 j β h (prismMap (M * L.val) L.val) z)
    hs hn (fun x => ?_) (fun L => hb M L i)).const_mul (h^2/2)
  refine ((Fixed.kernel hN hβ hh j M x).const_mul ((x i : ℝ)^2)).congr' ?_
  filter_upwards [Fixed.near x] with L hx
  rw [hx.project M]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mass
