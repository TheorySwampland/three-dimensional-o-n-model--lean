module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Place.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Ready

/-! Allocation of the pointwise substitution errors. Each level
uses its own allowance before taking the average over panel heights. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid

open Finset StatisticalMechanics Scale UniqueCFT.Entropy
open NonGaussian (betaChi)
open Trial.Magnetic (old localH)

variable {ν μ : State} {R : ℕ} {N X U₀ B : ℝ} {c : Site} {S J U V P W : Finset Site}
    {D : Finset Label} {d : Rate} (t : Grid ν R N)

theorem inductive_of_local (hμ : ResamplesWindow betaChi V μ) (hp : Disjoint P W)
    (hB : 0 ≤ B)
    (h : ∀ s ∈ Set.Icc (0:ℝ) 1, ∃ e : ℕ → ℝ,
      (∀ i < t.f, 0 ≤ e i) ∧
      (∀ ω : t.Ω U, ∀ i < t.f, t.Local ω i (t.good ω i)
        (localH μ X V) (old (truth P)) (old (D ∪ (t.panel W s).read)) (e i)) ∧
      ∀ i < t.f, e i ≤ B / N^9 + B * whiteCost ν R t.r N t.α (step t.J) 1024 (t.height i)) :
    t.Inductive U W μ X V P D B := by
  have hj : 0 ≤ cmi (Shell.H μ X V) (truth P) D (truth W) :=
    (Shell.submodular hμ X).cmi_nonneg_of_disjoint (truth_disjoint hp)
  intro s hs
  obtain ⟨e,he,hl,hc⟩ := h s hs
  refine ⟨e,he,hl,fun i hi => (hc i hi).trans (add_le_add ?_ ?_)⟩
  · exact div_le_div_of_nonneg_left hB (pow_pos t.size.base _)
      (pow_le_pow_right₀ t.size.one (by norm_num))
  · exact le_mul_of_one_le_right (mul_nonneg hB (t.whiteCost_nonneg 1024 i))
      (le_add_of_nonneg_right hj)

theorem quarter_of_inductive (g : Gap c R S)
    (hμ : ResamplesWindow betaChi V μ) (hw : 1/g.width ≤ N^t.β)
    (hp : Disjoint P (t.W g J)) (p : t.Prepared U₀ B) (hB : 0 ≤ B)
    (hκ : 4 * d.α ≤ tolerance t.α)
    (h : t.Inductive (t.U g J) (t.W g J) μ X V P D B) :
    t.Quarter (t.U g J) (t.W g J) μ X V P D d := by
  have hu : t.U g J ⊆ move c (box (2*R)) := Geometry.core_cover g J t.w
  have hj : 0 ≤ cmi (Shell.H μ X V) (truth P) D (truth (t.W g J)) :=
    (Shell.submodular hμ X).cmi_nonneg_of_disjoint (truth_disjoint hp)
  intro s hs
  obtain ⟨e,he,hl,hc⟩ := h s hs
  exact t.replace_le g hμ hw hp (Y := t.panel (t.W g J) s) (Subset.refl _) he hl
    (t.spend_paid hu p.large hj (by norm_num) p.room hB hc (p.failure hu)
      d.constant hκ p.spend)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid
