module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Guard.Scale

/-! Sum the prices of finitely many cut alternatives on the same ball. Each integral is taken against the same exterior test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest

open Finset Filter MeasureTheory Network
open Reference Recovery.Letter
open Depth.Radial.Magnetic.Word.Restore.Product
open Shield.Raw.Gate (discount discount_value)
open scoped Classical

variable {μ : FieldLaw 2} {U : Set Volume.Space} {X Y : Field 2 → ℝ}
    {D : Type} [Fintype D] {V : Reader (D × Tag.Bits)}
    {R : Spot → Prop} {δ t K s η a b c d : ℝ} {ht : 100 ≤ s}

local notation "P₀" => guardedLayout R μ V δ t K ht η a
local notation "ν₀" => discount μ.toMeasure d

theorem Bound.add (h : Bound P₀ ν₀ U X b) (g : Bound P₀ ν₀ U Y c) :
    Bound P₀ ν₀ U (X + Y) (b+c) := by
  refine ⟨add_nonneg h.nonneg g.nonneg,?_,?_⟩
  · refine ⟨?_,(h.test.2.1.and g.test.2.1).mono fun _ hxy => add_nonneg hxy.1 hxy.2,
      h.test.2.2.add g.test.2.2⟩
    obtain ⟨hx,p,hp⟩ := h.test.1
    obtain ⟨hy,q,hq⟩ := g.test.1
    exact ⟨hx.add hy,p+q,(hp.and hq).mono fun _ hxy =>
      (abs_add_le _ _).trans (add_le_add hxy.1 hxy.2)⟩
  intro S H u hS hH hu hh
  have he : value ν₀ (H*(X+Y)) = value ν₀ (H*X) + value ν₀ (H*Y) := by
    rw [mul_add,discount_value,discount_value,discount_value,← mul_add (Real.exp (-d))]
    exact congrArg (Real.exp (-d) * ·) (integral_add (hH.1.mul h.test.1).integrable
      (hH.1.mul g.test.1).integrable)
  rw [he,add_mul]
  exact add_le_add (h.apply hS hH hu hh) (g.apply hS hH hu hh)

theorem Bound.finset_sum {I : Type*} {Z : I → Field 2 → ℝ} {p : I → ℝ}
    (S : Finset I) (h : ∀ i ∈ S, Bound P₀ ν₀ U (Z i) (p i)) :
    Bound P₀ ν₀ U (∑ i ∈ S, Z i) (∑ i ∈ S, p i) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [sum_empty,sum_empty]
    exact .zero
  | @insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest
end
