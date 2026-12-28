module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Place.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Raw
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Meeting

/-! On the lattice the restricted entropy table agrees with the full
one at every candidate, including after the common panel is appended. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy Scale
open NonGaussian (betaChi boxSum)
open NonGaussian.Threshold (boxSum_pos)
open scoped ENNReal

variable {ν : State} {R : ℕ} {N : ℝ} {J : Finset Site}
    {c : Site} {d : Rate} (t : Grid ν R N) (g : Gap c R J)

theorem estimate_of_quarter (hν : IsFreeBoundaryState betaChi ν)
    (hw : 1/g.width ≤ N^t.β) (hn : 343 ≤ N) (hκ : 4*d.α ≤ tolerance t.α)
    (hroom : 4 * panelConstant t.α t.C t.J * magneticConstant t.α t.C t.J ≤ N^(epsilon t.α/4))
    (h : t.tail g d.C d.α → t.Quarter (t.U g J) (t.W g J) ν (boxSum ν R)
      (J ∪ g.P ∪ t.W g J) g.P (truth J) d) :
    t.estimate g hν d.C d.α := by
  intro he
  let V := J ∪ g.P ∪ t.W g J
  have hμ : ResamplesWindow betaChi V ν := resamplesWindow_of_gibbs (free_isGibbs hν) V
  have hp : g.P ⊆ V := subset_union_right.trans subset_union_left
  have hv : t.W g J ⊆ V := subset_union_right
  have hd : sites (truth J) ⊆ V := by
    rw [sites_truth]
    exact subset_union_left.trans subset_union_left
  have hh := t.paid_average g (boxSum_pos hν R) le_rfl hμ hp hv hd (fun _ _ _ => le_rfl)
    hw hn hκ hroom (h he)
  have hp' : sites (truth g.P) ⊆ V := by rwa [sites_truth]
  have hv' : sites (truth (t.W g J)) ⊆ V := by rwa [sites_truth]
  rw [Shell.cmi_eq ν _ hp' hd hv'] at hh
  rw [← (White.table hν (boxSum ν R)).exact_cost]
  refine le_trans (le_of_eq ?_) hh
  apply lintegral_congr
  intro s
  apply lintegral_congr
  intro ω
  have hd' : sites (truth J ∪ (t.panel (t.W g J) s).read) ⊆ V := by
    rw [sites_union,sites_read]
    exact union_subset hd hv
  have ha : sites (truth (t.A (t.U g J) ω)) ⊆ V := by
    rw [sites_truth]
    exact (t.chosen g hw ω).trans hv
  exact congrArg ENNReal.ofReal (Shell.cmi_eq ν _ hp' hd' ha).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid
end
