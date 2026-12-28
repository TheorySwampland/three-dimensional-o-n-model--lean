module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Build
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Translate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Trim

/-! # Exact inclusion of all reports at a smaller cutoff -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology


namespace Net

variable {L M ℓ : ℝ} {k : ℕ}

theorem cells_mono (k : ℕ) (h : L ≤ M) : cells k L ⊆ cells k M := by
  intro i hi
  have hd := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 100 * (k : ℝ))
  obtain ⟨hb, hr⟩ := Finset.mem_filter.mp hi
  refine Finset.mem_filter.mpr ⟨?_, hr.trans (max_le_max le_rfl hd)⟩
  exact mem_box_norm.mpr ((mem_box_norm.mp hb).trans
    (Nat.cast_le.mpr (Nat.ceil_mono hd)))

def includeIndex (k : ℕ) (h : L ≤ M) : Index k L ↪ Index k M :=
  ⟨fun i => ⟨i.val, cells_mono k h i.property⟩, fun _ _ e => Subtype.ext (congrArg (fun x : Index k M => x.val) e)⟩

theorem trim_table (W : Window) (ν : Law) (H : Marks)
    (hk : 4 ≤ (k : ℝ)) (hℓ : 4 ≤ ℓ) (hL : 1 ≤ L) (h : L ≤ M) (ω : Public H) :
    Root.Trim (table W ν H k ℓ M ω) (table W ν H k ℓ L ω) (includeIndex k h) (100 * L) := by
  have hh (i : Index k L) (b : Option Posterior.Axis) (a : Fin 2) :
      W.channel ν (reach ℓ L) k ℓ ω.2.1 (H.height ω.2.2 i) (center k ℓ ω.1 ω.2.1 i) b a =
      W.channel ν (reach ℓ M) k ℓ ω.2.1 (H.height ω.2.2 i) (center k ℓ ω.1 ω.2.1 i) b a := by
    funext σ
    exact (W.channel_eq_tsum (fun v => weight_mem W ν hk hℓ hL ω.1 ω.2.1 i
      (H.height ω.2.2 i) b (v := v)) a σ).trans
      (W.channel_eq_tsum (fun v => weight_mem W ν hk hℓ (hL.trans h)
        ω.1 ω.2.1 (includeIndex k h i) (H.height ω.2.2 i) b (v := v)) a σ).symm
  refine ⟨rfl, fun _ => rfl, fun i => hh i none, fun i b => hh i (some b), ?_⟩
  intro j hj
  have hj' : j.val ∈ cells k L := by
    apply (radial (by linarith : 1 ≤ (k : ℝ)) hL j.val ω.2.1).mpr
    simpa only [table, origin, relative, show embed 0 = 0 by ext; simp [embed],
      smul_zero, turn_zero, sub_zero, Geometry.interaction_radius] using hj
  exact ⟨⟨j.val, hj'⟩, rfl⟩

end Net

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid
end
