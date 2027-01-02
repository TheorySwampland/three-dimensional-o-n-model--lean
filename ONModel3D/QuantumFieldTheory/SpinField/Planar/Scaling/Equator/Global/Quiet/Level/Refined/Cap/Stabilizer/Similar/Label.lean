module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Similar.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Swap.Layer
import Mathlib.Tactic.Ring

/-! Every annular distance label and its truncation scale with the disk radius. This identifies the pullback of a sublevel on the two measured rings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Similar

open Set Metric
open Cap.Window (ring)
open Swap (Narrow)
open Refined.Cell (tile index Resolves algebra anchor anchor_mem envelope sheets wide)
open Refined.Congruence (Twins Tracks Pairs)
open UniqueCFT.Geometry.Wedge (Motion conjugate)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M N : Set ℂ → VonNeumannAlgebra H} {Ω x : H} {U : Motion H}
    {V A B : Set ℂ} {c d : ℂ} {b i o a a' α m u : ℝ} {k : ℕ}
    {ι ι' : Type} [DecidableEq ι] [Fintype ι] [DecidableEq ι'] [Fintype ι']
    {D : ι → Set ℂ} {D' : ι' → Set ℂ}

local notation "T" => ring c i o
local notation "T'" => ring 0 (α*i) (α*o)
local notation "φ" => place α c

open Swap (label layer)

theorem scale (hα : 0 < α) (hu : α*b < 2) (hn : Narrow b i o)
    (hd : Section.Axis d) {z : ℂ} (hz : z ∈ T) :
    label 0 (α*b) false d (φ z) = α*label c b false d z := by
  have ht : φ z ∈ T' := by rw [← belt hα c]; exact mem_image_of_mem _ hz
  have he : Swap.axis 0 (α*b) d = φ (Swap.axis c b d) := by
    rw [Swap.axis,place,Swap.axis,add_sub_cancel_left,zero_add,Swap.delta,Swap.delta,
      smul_smul,mul_div_assoc]
  rw [(narrow hα hu hn).actual ht hd,hn.actual hz hd]
  change dist (φ z) (Swap.axis 0 (α*b) d) = α*dist z (Swap.axis c b d)
  rw [he,place,place,dist_smul₀,Real.norm_of_nonneg hα.le,dist_sub_right]

theorem image_layer (hα : 0 < α) (hu : α*b < 2) (hn : Narrow b i o)
    (ha : A ⊆ T) (hv : A ⊆ V) (hv' : φ '' A ⊆ V) (hd : Section.Axis d) (r : ℝ) :
    φ '' (A ∩ layer V c b false d r) = φ '' A ∩ layer V 0 (α*b) false d (α*r) := by
  ext z
  constructor
  · rintro ⟨x,⟨hx,_,hh⟩,rfl⟩
    have hp := mem_image_of_mem φ hx
    refine ⟨hp,hv' hp,?_⟩
    change label 0 (α*b) false d (φ x) < α*r
    rw [scale hα hu hn hd (ha hx),mul_lt_mul_iff_right₀ hα]
    exact hh
  rintro ⟨⟨x,hx,rfl⟩,_,hh⟩
  change label 0 (α*b) false d (φ x) < α*r at hh
  rw [scale hα hu hn hd (ha hx),mul_lt_mul_iff_right₀ hα] at hh
  exact ⟨x,⟨hx,hv hx,hh⟩,rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Similar
end
