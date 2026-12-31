module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Edge.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Edge.Moving
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A lower bound for the clipped entropy defect, with no cost for the choice of radial intervals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge

open Metric Set Bow.Fan
open Latitude (widths)

variable {C h : ℝ} {g : Chart} {X Y : ℝ → Set ℂ}

open Filter MeasureTheory
open Loop.Ratio (radius)
open Latitude (belt)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped ENNReal Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {x : H} {t : ℝ × ℝ → ℝ} {θ : ℝ}

def Ready (C h : ℝ) (g : Chart) (X Y : ℝ → Set ℂ) (θ : ℝ) (t : ℝ × ℝ → ℝ) :=
  ∀ r ∈ widths, Slice.Readable (radius (θ,r)) (t (θ,r)) (cut C h g X r) (cut C h g Y r)

theorem four (hs : Slice.Separated G x t) (ht : θ ∈ belt) (s : Sweep C h X Y g)
    (ha : Ready C h g X Y θ t) (hh : 0 < h) (hC : 0 ≤ C*h) (hc : C*h ≤ 1/16) :
    ∀ᵐ r : ℝ, r ∈ widths → Slice.Four G x t (θ,r) (cut C h g X r) (cut C h g Y r) := by
  have hv (j : ℤ) : ∀ᵐ r : ℝ, r ∈ pane C h j →
      Slice.Four G x t (θ,r) (cut C h g X r) (cut C h g Y r) := by
    refine hs θ ht (pane C h j) (fun _ hr => hr.1) _ _ (cut_moving s s.left j)
      (cut_moving s s.right j) ?_ (fun _ hr => ha _ hr.1)
    intro r hr
    obtain ⟨h₁,h₂,_⟩ := radii hh C r
    have hd : h ≤ deep C h r := h₁.trans ((le_add_of_nonneg_right hh.le).trans h₂)
    have hρ : 0 < g.radius r := lt_of_lt_of_le (by norm_num) (s.rim r hr.1).size.1
    exact ⟨g.radius r*(h^3/32),by positivity,gap (s.rim r hr.1) hh hd h₁ (s.left.open_set _ hr.1)
      (s.right.open_set _ hr.1) hC hc⟩
  filter_upwards [ae_all_iff.mpr hv] with r he hr
  exact he (slot C h r) ⟨hr,rfl⟩

theorem lower (N : Network G) (hw : Paid G C h) (hs : Slice.Separated G x t)
    (ht : θ ∈ belt) (s : Sweep C h X Y g) (ha : Ready C h g X Y θ t)
    (hh : 0 < h) (hC : 0 ≤ C*h) (hc : C*h ≤ 1/16) :
    ∀ᵐ r : ℝ, r ∈ widths → -(h ^ ((5:ℝ)/4)) ≤
      Bow.defect (Slice.entropy G x t (θ,r)) (cut C h g X r) (cut C h g Y r) := by
  filter_upwards [four hs ht s ha hh hC hc] with r he hr
  obtain ⟨h₁,h₂,_⟩ := radii hh C r
  have hd := h₁.trans ((le_add_of_nonneg_right hh.le).trans h₂)
  have hp : 0 < Level.orbit (θ,r) := Level.orbit_pos ⟨ht,hr⟩
  have hv : Slice.arm (Table.net G (θ,r)) G.vacuum (cut C h g X r) (cut C h g Y r) ≤
      ENNReal.ofReal (h ^ ((5:ℝ)/4)) :=
    clipped N hw hh hp (s.rim r hr) hd h₁ (s.left.open_set r hr) (s.right.open_set r hr)
  have hu := ENNReal.toReal_mono ENNReal.ofReal_ne_top hv
  rw [ENNReal.toReal_ofReal (by positivity)] at hu
  rw [(he hr).eq]
  exact (neg_le_neg hu).trans (by rw [← zero_sub]; exact sub_le_sub ENNReal.toReal_nonneg le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge
end
