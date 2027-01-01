module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Contact.Reference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! Move the small-sphere estimate to any fixed radius separated from all the other legs. This argument uses only integrability of a smaller complete cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Contact

open Filter MeasureTheory Set
open UniqueCFT.Rigidity.Profile (Vector)
open QFTInfra.Foundation (radius)
open Current.Multiple (norm_le_radius radius_le_norm)
open Insertion
open scoped Topology Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r s t ε : ℝ} {f g : Vector → E}


variable {ι : Type} [Fintype ι] {x : ι → Vector} {d : ι → ℝ} {α : Vector → E} {i : ι}

theorem hard_on {S : Set Vector} (h : Admissible x d f α)
    (hd : ∀ i, ∃ r > 0, ∀ z ∈ S, r ≤ radius (z - x i)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ z ∈ S, hard x d t f z = f z := by
  have he (j : ι) : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ z ∈ S, t*d j < radius (z - x j) := by
    obtain ⟨r,hr,hz⟩ := hd j
    filter_upwards [(Shrinks.radius (h.positive j)).tendsto.eventually (gt_mem_nhds hr)] with t ht z hu
    exact lt_of_lt_of_le ht (hz z hu)
  filter_upwards [eventually_all.mpr he] with t ht z hz
  rw [hard,ite_eq_left (fun j => ht j z hz)]

theorem away {S : Set Vector} (hS : MeasurableSet S) (h : Admissible x d f α)
    (hd : ∀ i, ∃ r > 0, ∀ z ∈ S, r ≤ radius (z - x i)) :
    IntegrableOn f S := by
  obtain ⟨t,ht,he⟩ := ((hard_eventually h).and (hard_on h hd)).exists
  exact ht.integrableOn.congr_fun he hS

theorem clear_ring (h : Admissible x d f α) (ht : 0 < t)
    (hx : ∀ j, j ≠ i → r < ‖x i - x j‖) :
    IntegrableOn (near x f i) (annulus r t) := by
  have he (j : ι) : ∃ s > 0, ∀ z ∈ annulus r t, s ≤ radius (x i + z - x j) := by
    by_cases hh : j = i
    · refine ⟨t,ht,fun z hz => ?_⟩
      rw [hh,add_sub_cancel_left]
      exact hz.1.le
    refine ⟨‖x i - x j‖ - r,sub_pos.mpr (hx j hh),fun z hz => ?_⟩
    have hm : x i - x j = (x i + z - x j) - z := by abel
    apply le_trans _ (norm_le_radius _)
    have ha := norm_sub_le (x i + z - x j) z
    rw [← hm] at ha
    linarith only [ha,hz.2,norm_le_radius z]
  have ha (j : ι) : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ z ∈ annulus r t,
      ε*d j < radius (x i + z - x j) := by
    obtain ⟨s,hs,hz⟩ := he j
    filter_upwards [(Shrinks.radius (h.positive j)).tendsto.eventually (gt_mem_nhds hs)] with ε hε z hu
    exact lt_of_lt_of_le hε (hz z hu)
  obtain ⟨ε,hε,hz⟩ := ((hard_eventually h).and (eventually_all.mpr ha)).exists
  refine (hε.comp_add_left (x i)).integrableOn.congr_fun ?_ (measurable_annulus r t)
  intro z hv
  change hard x d ε f (x i + z) = _
  rw [hard,ite_eq_left (fun j => hz j z hv)]
  rfl

theorem clear_cut (h : Admissible x d f α) (hr : 0 < r)
    (hx : ∀ j, j ≠ i → r < ‖x i - x j‖) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Integrable (cut r (t*d i) (near x f i)) := by
  have ha := Shrinks.radius (h.positive i)
  filter_upwards [ha.pos,ha.tendsto.eventually (gt_mem_nhds hr)] with t ht ht'
  rw [cut_indicator ht'.le]
  exact (clear_ring h ht hx).integrable_indicator (measurable_annulus _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Contact
end
