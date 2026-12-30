module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Paired
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Channel

/-! A kit of tables and its two linear maps on radial states. A marked
sphere acts by subtracting the finite-rank operator formed from the maps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open Critical.Interaction (Kernel)
open Mobius (Inner sphere)
open Mobius.Table (Kit Clean state cut coef)
open Stress (magneticExtension)
open Stress.Insertion.Radial (Space)
open scoped InnerProductSpace

variable {κ : Type} [Fintype κ]

/-- The synthesis and reading maps of the inner and outer templates and
the finite matrix used by the cut. -/
structure LinearKit (K : Kernel 2) (Δ : ℝ) (k : Kit κ)
    (f : (κ → ℝ) →L[ℝ] Space (magneticExtension K) Δ)
    (g : Space (magneticExtension K) Δ →L[ℝ] κ → ℝ)
    (D : (κ → ℝ) →L[ℝ] κ → ℝ) : Prop where
  inside : ∀ i, k.inner i ∈ Clean (Inner 0 1)
  outside : ∀ i, k.outer i ∈ Clean (Inner 0 1)
  synth : ∀ a, f a = ∑ i, a i • state K Δ (k.inner i)
  read : ∀ x i, g x i = ⟪state K Δ (k.outer i),x⟫_ℝ
  dual : ∀ i j, k.entry i j = entry i j D

namespace LinearKit

variable {K : Kernel 2} {Δ : ℝ} {k : Kit κ}
    {f : (κ → ℝ) →L[ℝ] Space (magneticExtension K) Δ}
    {g : Space (magneticExtension K) Δ →L[ℝ] κ → ℝ}
    {D : (κ → ℝ) →L[ℝ] κ → ℝ}
    {T : Mobius.Table} {x : Space (magneticExtension K) Δ}
    (h : LinearKit K Δ k f g D)

include h

open scoped Classical in
theorem synth_single (j : κ) : f (Pi.single j 1) = state K Δ (k.inner j) := by
  rw [h.synth]
  simp [Pi.single_apply,ite_smul]

theorem pairing (hc : Thermal.Dose.Leg.Geometry K Δ) (i j : κ) :
    Mobius.Table.value K (Mobius.Table.act Δ (sphere 0 1 one_pos) (k.outer i) * k.inner j) =
      entry i j (g.comp f) := by
  classical
  rw [entry_apply,ContinuousLinearMap.comp_apply,h.synth_single,h.read]
  exact (Mobius.Table.inner_state hc.conformal (h.outside i) (h.inside j)).symm

theorem coefficient (hc : Thermal.Dose.Leg.Geometry K Δ) (hT : Paired K Δ T x) (i : κ) :
    coef K Δ k.entry k.outer i T = D (g x) i := by
  rw [apply_eq_sum,coef]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h.dual,h.read x j,hT.read hc (h.outside j)]

theorem subtract (hc : Thermal.Dose.Leg.Geometry K Δ) (hT : Paired K Δ T x) :
    Paired K Δ (cut K Δ k.entry k.inner k.outer T) ((1 - f.comp (D.comp g)) x) := by
  let a := coef K Δ k.entry k.outer
  let Y := ∑ i, a i T • k.inner i
  have hY : Y ∈ Clean (Inner 0 1) :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h.inside i)
  have he : state K Δ Y = f (D (g x)) := by
    rw [h.synth]
    unfold Y a
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,h.coefficient hc hT i]
  change Paired K Δ (T - Y) (x - f (D (g x)))
  rw [← he]
  exact hT.sub (.inside hY)

end LinearKit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
