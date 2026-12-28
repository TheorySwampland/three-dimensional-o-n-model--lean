module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral.Surface
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Visible.Sample

/-! A comparison of products of unnormalized free-state characters.
It contains no reference probe, axial denominator, exponent or
field observable. The inner tail starts after the first mesh has
been fixed. The two charge words have identical sign order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral

open Critical Critical.Interaction Collision Filter NonGaussian Threshold QFTInfra.Foundation
open Reflect (positive sites normalized channel)
open Visible (Samples)
open UniqueCFT.Kelvin (positions positions_twice)
open Stress.Fusion.Charge (signs)
open scoped Topology

variable {ν : State} {m : ℕ} {P Q : FieldLaw 2} {x y : Config 2 (m+m)}

def Compare (ν : State) (m : ℕ) : Prop :=
  ∀ x y : Config 2 (m+m), Surface x → Surface y →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ᶠ j in atTop,
      positive ν (positions x) i * positive ν y j ≤
        (1 + ε) * (positive ν (positions y) i * positive ν x j)

def Test (ν : State) : Prop := ∃ᶠ m in atTop, Compare ν m

def entry (Q : FieldLaw 2) (x : Config 2 (m+m)) :=
  channel (normalizedKernel Q) (signs m m) x

variable (hν : IsFreeBoundaryState betaChi ν) (ha : Samples ν P) (hb : Samples ν Q)
    (h : Compare ν m)

include hν ha

theorem nonnegative (hi : Function.Injective x) : 0 ≤ entry P x := by
  obtain ⟨_, _, ht⟩ := ha
  refine ge_of_tendsto' (ht.charge (signs m m) hi) fun j => ?_
  rw [normalized hν]
  exact div_nonneg (Reflect.nonneg hν _ _) (pow_pos (half_pos (axial_pos hν _)) _).le

include hb h

theorem Compare.order (hx : Surface x) (hy : Surface y) :
    entry P (positions x) * entry Q y ≤ entry P (positions y) * entry Q x := by
  obtain ⟨u, hu, h₁⟩ := ha
  obtain ⟨v, hv, h₂⟩ := hb
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have he := (ht.const_add 1).mul_const (entry P (positions y) * entry Q x)
  rw [add_zero, one_mul] at he
  refine le_of_tendsto_of_tendsto tendsto_const_nhds he ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  refine le_of_tendsto_of_tendsto
    ((h₁.charge (signs m m) hx.inverse.1).mul_const (entry Q y))
    (((h₁.charge (signs m m) hy.inverse.1).mul_const (entry Q x)).const_mul (1 + ε)) ?_
  filter_upwards [hu.eventually (h x y hx hy ε hε)] with i hi
  refine le_of_tendsto_of_tendsto
    ((h₂.charge (signs m m) hy.1).const_mul _)
    (((h₂.charge (signs m m) hx.1).const_mul _).const_mul (1 + ε)) ?_
  filter_upwards [hv.eventually hi] with j hj
  rw [normalized hν, normalized hν, normalized hν, normalized hν,
    div_mul_div_comm, div_mul_div_comm, ← mul_div_assoc]
  exact (div_le_div_iff_of_pos_right (mul_pos (pow_pos (half_pos (axial_pos hν _)) _)
    (pow_pos (half_pos (axial_pos hν _)) _))).mpr hj

theorem Compare.cross (hx : Surface x) (hy : Surface y) :
    entry P (positions x) * entry Q y = entry P (positions y) * entry Q x :=
  le_antisymm (h.order hν ha hb hx hy) (h.order hν ha hb hy hx)

omit hb in
theorem Compare.mirror (hx : Surface x) : entry P (positions x) = entry P x := by
  have he := h.cross hν ha ha hx hx.inverse
  rw [positions_twice, ← sq, ← sq] at he
  exact (sq_eq_sq₀ (nonnegative hν ha hx.inverse.1) (nonnegative hν ha hx.1)).mp he

theorem Compare.product (hx : Surface x) (hy : Surface y) :
    entry P x * entry Q y = entry P y * entry Q x := by
  have he := h.cross hν ha hb hx hy
  rwa [h.mirror hν ha hx, h.mirror hν ha hy] at he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral
end
