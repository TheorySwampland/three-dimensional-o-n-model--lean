module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Grade.Frequency

/-! Extract a highest frequency with all the given rotation-invariant linear constraints, using only finiteness of the exact energy layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Grade

open QFTInfra.CFT QFTInfra.Foundation Filter Stress Stress.Insertion.Radial
open StressTensor.Unitarity
open scoped Topology InnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ p t l d : ℝ} {i j : Fin 3}
    {x y : Space G Δ} {a b : Fin 3} {n : ℕ} {z : Config 2 n}
variable (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)


variable (W : Submodule ℝ (Space G Δ))
    (hW : ∀ B : Tensor, B.transpose * B = 1 → ∀ v ∈ W, spatial G Δ B v ∈ W)
    [FiniteDimensional ℝ (level G Δ d)]

def inside (W : Submodule ℝ (Space G Δ)) (d : ℝ) : Submodule ℝ (level G Δ d) :=
  W.comap (level G Δ d).subtype

include hW

theorem invariant (h : i ≠ j) (u : level G Δ d) (hu : u.val ∈ W) :
    (generator hc hb d h u).val ∈ W := by
  let V := W ⊓ level G Δ d
  let : FiniteDimensional ℝ V := Submodule.finiteDimensional_of_le inf_le_right
  have ht (t : ℝ) : Stress.Insertion.Radial.turn G Δ i j t u.val ∈ V :=
    ⟨hW _ (plane_orthogonal h t) _ hu, (mem.mp u.property).turn hc hb h t⟩
  have hd := velocity_deriv hc hb (transverse_bound hc hb) h (mem.mp u.property).band
  have hv : angularVelocity G Δ i j u.val ∈ V := by
    refine V.isClosed_of_finiteDimensional.mem_of_tendsto hd.tendsto_slope_zero ?_
    exact Eventually.of_forall fun t => V.smul_mem _ (V.sub_mem (ht (0+t)) (ht 0))
  exact W.neg_mem hv.1

theorem stable : Ward.Spin.Stable (action hc hb d) (inside W d) :=
  fun u hu =>
    ⟨invariant hc hb W hW (by decide : (0:Fin 3) ≠ 1) u hu,
      invariant hc hb W hW (by decide : (0:Fin 3) ≠ 2) u hu,
      invariant hc hb W hW (by decide : (1:Fin 3) ≠ 2) u hu⟩

theorem peak {s : ℝ} (hs : 0 < s) {x : level G Δ d}
    (hw : x.val ∈ W) (hn : x ≠ 0) (he : (action hc hb d).C x = (s*(s+1)) • x) :
    ∃ u v : level G Δ d, u.val ∈ W ∧ v.val ∈ W ∧ u ≠ 0 ∧
      Frequency.TopPair (action hc hb d) s u v := by
  obtain ⟨u,hu,v,hv,hn',hp⟩ := Frequency.peak _ (stable hc hb W hW) hs hw hn he
  exact ⟨u,v,hu,hv,hn',hp⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Grade
end
