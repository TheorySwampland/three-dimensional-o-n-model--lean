module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Place.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Fisher.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Panel

/-! The support of every potential tag lies in the same region as
the selected sample. This permits the Fisher price on a prefix to pay
the integrated magnetic part of the replacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy Scale
open NonGaussian (betaChi boxSum)
open scoped ENNReal

def panelConstant (α C : ℝ) (J : ℕ) :=
  12 + |Pulse.allowance C (Pulse.order (sigma α (step J)))|

variable {ν μ : State} {R : ℕ} {N X : ℝ} {S J V : Finset Site}
    {c : Site} {D : Finset Label} {d : Rate} (t : Grid ν R N) (g : Gap c R S)

theorem paid_average (hx : 0 < X) (hc : X ≤ boxSum ν R)
    (hμ : ResamplesWindow betaChi V μ) (hp : g.P ⊆ V)
    (hv : t.W g J ⊆ V) (hd : sites D ⊆ V)
    (hm : ∀ j : Trial.Magnetic.Tag, j.2.1 ⊆ t.W g J → ∀ k, Pulse.error μ j k ≤ Pulse.error ν j k)
    (hw : 1/g.width ≤ N^t.β) (hn : 343 ≤ N) (hκ : 4*d.α ≤ tolerance t.α)
    (hroom : 4 * panelConstant t.α t.C t.J * magneticConstant t.α t.C t.J ≤ N^(epsilon t.α/4))
    (h : t.Quarter (t.U g J) (t.W g J) μ X V g.P D d) :
    t.average (t.U g J) (t.W g J)
      (fun Y A => cmi (Shell.H μ X V) (truth g.P) (D ∪ Y.read) (truth A)) ≤
      ENNReal.ofReal (d.C / (N^d.α)^2 * (1 + cmi (Shell.H μ X V) (truth g.P) D
        (truth (t.W g J))) / 2) := by
  have hs : Disjoint g.P (t.W g J) := g.middle_inner.mono_right Geometry.region_middle
  have hj : 0 ≤ cmi (Shell.H μ X V) (truth g.P) D (truth (t.W g J)) :=
    (Shell.submodular hμ X).cmi_nonneg_of_disjoint (truth_disjoint hs)
  let p := t.fisherPrice (t.U g J) hx hc hμ hp hv hd hs hm
    (fun ω b _ hi => t.covers_all g hw hi ω b)
  have hb : 12 ≤ panelConstant t.α t.C t.J := le_add_of_nonneg_right (abs_nonneg _)
  have he : Pulse.allowance t.C (Pulse.order t.σ) ≤ panelConstant t.α t.C t.J :=
    (le_abs_self _).trans (le_add_of_nonneg_left (by norm_num))
  have hi (s : ℝ) : sites (D ∪ (t.panel (t.W g J) s).read) ⊆ V := by
    rw [sites_union,sites_read]
    exact union_subset hd hv
  refine h.average_le hj (MagneticPrice.paid_panel (D := fun s => D ∪ (t.panel (t.W g J) s).read)
    p (Geometry.core_cover g J t.w) hn hj ((by norm_num : (0:ℝ) ≤ 12).trans hb)
    (div_le_div_of_nonneg_right he (by positivity)) ?_ d.constant hκ hroom hμ hp
    (fun s _ => hi s) hv (t.fisher_integrable X hμ hp hv hd))
  exact mul_le_mul hb (le_add_of_nonneg_left zero_le_one) hj
    ((by norm_num : (0:ℝ) ≤ 12).trans hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid
end
