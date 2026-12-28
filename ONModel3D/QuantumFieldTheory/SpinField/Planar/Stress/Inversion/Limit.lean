module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Inversion.Geometric

/-! No account of the scalar part of the four-point function is
required. The chord estimate on a single null sequence is enough. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology

namespace Inversion

open Filter Matrix Geometry ScalarStressKernel

open Conservation (Word frame frame_time frame_twice distinct_pair Permutes)
open Insertion.Radial (axisTime)
open Shear (diameter Direction shellPair)

variable {G : ScalarStressKernel 2 (Fin 2)} {K : Kernel 2} {Δ h : ℝ}
    {k n : ℕ} {l : Fin n → Fin 2 ⊕ Tensor} {y : Config 2 n}


open Shear (chordSquare shell_distinct)

theorem shell_continuous
    (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (u v : Direction) :
    ContinuousOn (fun h => shellPair K h u.val v.val) (Set.Ioo 0 1) := by
  have hi : ContinuousOn (fun h : ℝ => h⁻¹) (Set.Ioo 0 1) :=
    continuousOn_id.inv₀ (fun _ hh => hh.1.ne')
  let y (h : ℝ) : Config 2 4 := ![h⁻¹ • u.val, -(h⁻¹ • u.val), h • v.val, -(h • v.val)]
  have hy : ContinuousOn y (Set.Ioo 0 1) := by
    apply continuousOn_pi.mpr
    intro i
    fin_cases i
    · exact hi.smul continuousOn_const
    · exact (hi.smul continuousOn_const).neg
    · exact continuousOn_id.smul continuousOn_const
    · exact (continuousOn_id.smul continuousOn_const).neg
  refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
  have hp := (hc.smooth 4 (.inl ∘ ![i, i, j, j])).continuousOn
  rw [magneticExtension_spin] at hp
  exact hp.comp hy (fun _ hh => shell_distinct hh.1 hh.2 u v)

theorem shell_norm_continuous
    (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    {ι : Type} [Fintype ι] (u : ι → Direction) (c : ι → ℝ) :
    ContinuousOn (fun h => shellNorm K u c h / h ^ 6) (Set.Ioo 0 1) := by
  refine ContinuousOn.div ?_ (continuousOn_id.pow 6) (fun _ hh => pow_ne_zero 6 hh.1.ne')
  refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
  exact continuousOn_const.mul (shell_continuous hc (u i) (u j))

theorem highModes_of_seq
    (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    {α : Type*} {l : Filter α} [l.NeBot] {r a : α → ℝ} (hr : Tendsto r l (𝓝[>] 0))
    (ha : ∀ u v : Direction,
      Tendsto (fun j => chordSquare K (r j) u.val v.val / (r j) ^ 6 -
        a j * (1 - (u.val ⬝ᵥ v.val) ^ 2)) l (𝓝 0)) : HighModes K := by
  intro ι _ u c hcan
  exact (shell_convex hc u c).limit_zero_of_seq (shell_norm_nonneg hc u c)
    (shell_norm_continuous hc u c) hr (shell_limit_of_chord ha hcan)

end Inversion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
