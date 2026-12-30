module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Seam.Partition

/-! Transfer the same division to a rescaled annulus, including
the coordinate bounds on its six faces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Seam

open Critical Critical.Interaction Filter MeasureTheory QFTInfra.Foundation
open NonGaussian (betaChi)
open Thermal.Exclusion.Wall (vacuum Pair)
open Thermal.Exclusion.Wall.Separation (Annulus Window)
open Uniqueness (Realizes)
open scoped Topology BoundedContinuousFunction

variable {ι : Type} {l : Filter ι} {j : ι → ℕ} {u : ℕ → ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {M : FieldLaw 2} {t : ℝ}
    {v : SpinTest 2} {w : ℕ → SpinTest 2}

variable (r : Spacing) (Δ : ℝ) {g : Annulus 1} {F G H : ℕ → Annulus 1} {k : Face}

local notation "scale" => r.val ^ (Δ-3)
local notation "out" => Annulus.outward r Δ
local notation "inv" => (Subtype.mk r.val⁻¹ (inv_pos.mpr r.property) : Spacing)

theorem Side.scaled (h : Side k g) : Side k (out g) := by
  intro x hx
  have hg : g.val (r.val⁻¹ • x) ≠ 0 := fun he => hx (by
    change scale • g.val (r.val⁻¹ • x) = 0
    rw [he,smul_zero])
  have he : coordinate k (r.val⁻¹ • x) = r.val⁻¹ * coordinate k x := by
    rw [coordinate,coordinate,Pi.smul_apply,smul_eq_mul]
    split
    · rfl
    rw [mul_neg]
  have hh := h _ hg
  rw [he,← div_eq_inv_mul,le_div_iff₀' r.property,mul_one_div] at hh
  exact hh

theorem Thin.scaled (h : Thin v (fun n => (H n).val)) :
    Thin (scale • Scaling.Dilation.pull inv v) (fun n => (out (H n)).val) := by
  constructor
  · intro n x
    obtain ⟨c,hc,he⟩ := h.bound n (r.val⁻¹ • x)
    refine ⟨c,hc,?_⟩
    change scale • (H n).val (r.val⁻¹ • x) = c • scale • v (r.val⁻¹ • x)
    rw [he,smul_comm]
  intro x hx
  have hh : (r.val⁻¹ • x) 1 ≠ 0 := mul_ne_zero (inv_ne_zero r.property.ne') hx
  filter_upwards [h.away (r.val⁻¹ • x) hh] with n hn
  change scale • (H n).val (r.val⁻¹ • x) = 0
  rw [hn,smul_zero]

def Division.scaled (h : Division g F G) :
    Division (out g) (out ∘ F) (out ∘ G) where
  piece k := out ∘ h.piece k
  side k n := (h.side k n).scaled r Δ
  thin k := by
    obtain ⟨v,hv⟩ := h.thin k
    exact ⟨_,hv.scaled r Δ⟩
  sum n := by
    change scale • Scaling.Dilation.pull inv g.val =
      scale • Scaling.Dilation.pull inv (F n).val + scale • Scaling.Dilation.pull inv (G n).val +
        ∑ k, scale • Scaling.Dilation.pull inv (h.piece k n).val
    rw [h.sum n,map_add,map_add,map_sum,smul_add,smul_add,Finset.smul_sum]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Seam
end
