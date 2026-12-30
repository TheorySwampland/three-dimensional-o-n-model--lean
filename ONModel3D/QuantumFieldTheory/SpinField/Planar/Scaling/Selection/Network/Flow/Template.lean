module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mixture
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Formula
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Iteration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Sampled
import Mathlib.Tactic.Ring

/-! The finite words used by the response represent the two sets of
templates of the elimination. Their ladder matrices are radial pairings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open Critical.Interaction (Kernel)
open Mobius (sphere Inner)
open Mobius.Table (Kit Sound act stretch run)
open Stress (magneticExtension)
open Stress.Insertion.Radial (Space flow)
open scoped InnerProductSpace

variable {κ : Type}

namespace Frame

/-- The two template matrices reproduce the two tables of the elimination,
with inversion at the outer end. -/
structure Prints (F : Frame κ) (Δ : ℝ) (k : Kit κ) : Prop where
  inner : ∀ j, (∑ i, F.ends.right j i • (F.ends.inner i).product Δ F.ends.unit) = k.inner j
  outer : ∀ j, (∑ i, F.ends.left j i • (F.ends.outer i).product Δ F.ends.unit) =
    Mobius.Table.act Δ (sphere 0 1 one_pos) (k.outer j)

end Frame

variable [Fintype κ] {F : Frame κ} {N : Tuning κ} {K : Kernel 2} {Δ : ℝ}
    {k : Kit κ} {f : (κ → ℝ) →L[ℝ] Space (magneticExtension K) Δ}
    {g : Space (magneticExtension K) Δ →L[ℝ] κ → ℝ} {D : (κ → ℝ) →L[ℝ] κ → ℝ}

/-- All geometric and algebraic identifications at one reference law. -/
structure Realization (F : Frame κ) (N : Tuning κ) (K : Kernel 2) (Δ : ℝ) (k : Kit κ)
    (f : (κ → ℝ) →L[ℝ] Space (magneticExtension K) Δ)
    (g : Space (magneticExtension K) Δ →L[ℝ] κ → ℝ)
    (D : (κ → ℝ) →L[ℝ] κ → ℝ) : Prop where
  geometry : Thermal.Dose.Leg.Geometry K Δ
  linear : LinearKit K Δ k f g D
  small : ∀ i, k.inner i ∈ Mobius.Table.Clean (Mobius.Ball 0 Mobius.Table.unit)
  fit : Fit F
  soft : F.Soft N
  paid : F.Paid N F.bound
  prints : F.Prints Δ k

/-- The unit step, carrying a state one long period outwards. -/
def radial (K : Kernel 2) (Δ B : ℝ) : Space (magneticExtension K) Δ →L[ℝ] Space (magneticExtension K) Δ :=
  flow (magneticExtension K) Δ B⁻¹

namespace Realization

variable (h : Realization F N K Δ k f g D)
include h

theorem sound : Sound K Δ k F.protect F.ratio.val :=
  ⟨h.fit.protect,h.fit.ratio,h.geometry.conformal,h.geometry.continuous,h.small,h.linear.outside⟩

variable [MeasurableSpace κ] [DiscreteMeasurableSpace κ]

local notation "V" => reference K Δ k F.protect F.ratio.val
local notation "T₀" => radial K Δ F.ratio.val

theorem pairing (o : F.Tables) : matrix (bounded ((F.pairing o).form V)) = g.comp f := by
  refine matrix_ext fun i j => ?_
  rw [entry_matrix,bounded_finite,Frame.pairing_form h.paid,← h.linear.pairing h.geometry]
  have he := mixture_value K (F.ends.left i) (F.ends.right j)
    (fun p => (F.ends.outer p).product Δ F.ends.unit)
    (fun p => (F.ends.inner p).product Δ F.ends.unit)
  rw [h.prints.inner,h.prints.outer] at he
  refine (Finset.sum_congr rfl fun q _ => ?_).trans he.symm
  rw [h.fit.bridge_zero h.sound]

theorem ladders (o : F.Tables) (i j : κ) (n : ℕ) :
    (F.ladders o).form V (n+1,i,j) =
      F.rung (n+1) * entry i j (g.comp ((Channel.rest T₀ f g D ^ n).comp ((T₀).comp f))) := by
  classical
  rw [Frame.ladders_form h.paid]
  congr 1
  rw [entry_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,h.linear.synth_single,h.linear.read]
  have h₁ := h.linear.read_next h.geometry F.ratio_ge
    (Paired.inside (h.linear.inside j)) n (h.linear.outside i)
  have he := mixture_value K (F.ends.left i) (F.ends.right j)
    (fun p => stretch Δ (F.ratio.val^(n+1)) ((F.ends.outer p).product Δ F.ends.unit))
    (fun p => run K Δ k F.ratio.val 0 F.ratio.val n ((F.ends.inner p).product Δ F.ends.unit))
  conv_lhs at h₁ =>
    rw [← h.prints.inner j,← h.prints.outer i,map_sum,run_mix]
    simp only [map_smul]
  refine (Finset.sum_congr rfl fun q _ => ?_).trans (he.symm.trans h₁)
  rw [h.fit.bridge_succ h.sound]

end Realization

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
