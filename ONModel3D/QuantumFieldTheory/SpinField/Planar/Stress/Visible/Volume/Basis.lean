module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Volume.Trace
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Basis independence of the radial trace

Splitting the time in two turns the trace into a double sum of squared
matrix elements. Parseval and Tonelli give the same sum in either order.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Volume

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Insertion.Radial
open scoped InnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ t : ℝ} {ι κ : Type*}

theorem trace_basis (hc : G.IsConformal (fun _ => Δ)) (ho : BoundedOrbit G Δ)
    (ht : UnitRadius t) (e : HilbertBasis ι ℝ (Space G Δ)) (f : HilbertBasis κ ℝ (Space G Δ))
    (hs : Summable (fun i => ⟪e i,flow G Δ t (e i)⟫_ℝ)) :
    HasSum (fun j => ⟪f j,flow G Δ t (f j)⟫_ℝ) (∑' i, ⟪e i,flow G Δ t (e i)⟫_ℝ) := by
  let B := flow G Δ (Real.sqrt t)
  let a (i : ι) (j : κ) := ‖⟪f j,B (e i)⟫_ℝ‖^2
  have hr (i : ι) : (∑' j, a i j) = ⟪e i,flow G Δ t (e i)⟫_ℝ :=
    (f.tsum_norm_inner_sq (B (e i))).trans (flow_norm_sq hc ho ht (e i))
  have hl (j : κ) : (∑' i, a i j) = ⟪f j,flow G Δ t (f j)⟫_ℝ := by
    refine (tsum_congr fun i => ?_).trans
      ((e.tsum_norm_inner_sq (B (f j))).trans (flow_norm_sq hc ho ht (f j)))
    unfold a B
    rw [real_inner_comm,flow_symm hc ho ht.sqrt]
  have ha : Summable (Function.uncurry a) := by
    refine (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
      ⟨fun i => f.summable_norm_inner_sq (B (e i)),?_⟩
    exact hs.congr fun i => (hr i).symm
  have hb := (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mp ha.prod_symm
  have hf : Summable (fun j => ⟪f j,flow G Δ t (f j)⟫_ℝ) := hb.2.congr hl
  have hd := ha.tsum_comm
  simp only [hl,hr] at hd
  exact hd ▸ hf.hasSum


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Volume
end
