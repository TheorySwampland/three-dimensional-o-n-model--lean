module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Trial
import Mathlib.Tactic.Linarith

/-! Pass from the larger to the smaller redraw by testing the
conditional mean on the retained sites. The high part is controlled
by the retained marginal and the low part by the larger redraw. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward

open Filter MeasureTheory
open Wall (Pair vacuum)
open Wall.Separation Wall.Separation.Patch
open scoped Classical Topology

section

variable {D L B H J K : Set Site} {X : Reading} {a : ℝ}

private theorem high_cost (hx : Valid X) (H J : Set Site) (a : ℝ) :
    a * (∫ σ, above a 1 (average H J X) σ ∂vacuum) ≤ ∫ σ, X σ ∂replaced H J := by
  have hu := average_valid H J hx
  rw [show replaced H J = resample vacuum H J from rfl,integral_resample _ _ _ hx,
    ← integral_const_mul]
  refine integral_mono (((above_valid a 1 hu).int vacuum).const_mul _) (hu.int vacuum) fun σ => ?_
  change a * above a 1 (average H J X) σ ≤ average H J X σ
  by_cases h : a < average H J X σ
  · simp [above,Set.indicator,h,h.le]
  simpa [above,Set.indicator,h] using (hu.2 σ).1

private theorem low_cost (hr : Layer D L B H J K) (hx : Valid X) (hs : DependsOn X D)
    (ha : 0 < a) :
    (∫ σ, (1 - above a 1 (average H J X) σ) * X σ ∂replaced B K) ≤ a := by
  let U := above a 1 (average H J X)
  have hu := above_valid a 1 (average_valid H J hx)
  have hm : DependsOn U D := above_on _ _ (hr.scope hs)
  have hg : DependsOn (fun σ => 1 - U σ) H :=
    fun _ _ hh => congrArg (1 - ·) (above_on a 1 (average_on hr.ring X) hh)
  have hv := hu.complement.mul hx
  have hd : DependsOn (fun σ => (1 - U σ) * X σ) D :=
    fun _ _ hh => congrArg₂ (· * ·) (congrArg (1 - ·) (hm hh)) (hs hh)
  refine (hr.reset hv hd).trans_le ?_
  refine (integral_mono ((average_valid H J hv).int _) (integrable_const a) fun σ => ?_).trans_eq ?_
  · rw [average_factor J X hg]
    by_cases h : a < average H J X σ
    · simp [U,above,h,ha.le]
    simp [U,above,h,le_of_not_gt h]
  rw [integral_const,probReal_univ,one_smul]

private theorem split_cost (η : Measure Patch.Spin) [IsFiniteMeasure η] (hx : Valid X)
    {Y : Reading} (hy : Valid Y) :
    (∫ σ, X σ ∂η) ≤ (∫ σ, Y σ ∂η) + ∫ σ, (1 - Y σ) * X σ ∂η := by
  rw [← integral_add (hy.int η) ((hy.complement.mul hx).int η)]
  refine integral_mono (hx.int η) ((hy.int η).add ((hy.complement.mul hx).int η)) fun σ => ?_
  change X σ ≤ Y σ + (1 - Y σ) * X σ
  linarith only [mul_le_of_le_one_right (hy.2 σ).1 (hx.2 σ).2]

end

variable {ι : Type*} {l : Filter ι} {D L B H J K : ι → Set Site}
    {η : ι → Measure Patch.Spin} {P : ι → Pair}

theorem redraw_forward [∀ i, IsFiniteMeasure (η i)]
    (hr : ∀ᶠ i in l, Layer (D i) (L i) (B i) (H i) (J i) (K i))
    (hu : Dominates l D (fun i => replaced (B i) (K i)) η)
    (hd : Dominates l (fun i => D i ∩ H i) (fun _ => vacuum) η) :
    Dominates l D (fun i => replaced (H i) (J i)) η := by
  intro ε hε
  obtain ⟨a,ha,h₁⟩ := hu _ (half_pos hε)
  obtain ⟨b,hb,h₂⟩ := hd _ (half_pos hε)
  refine ⟨a/2*b,mul_pos (half_pos ha) hb,?_⟩
  filter_upwards [hr,h₁,h₂] with i hi h₁ h₂ X hx hs he
  let Y := above (a/2) 1 (average (H i) (J i) X)
  have hy : Valid Y := above_valid _ _ (average_valid _ _ hx)
  have hm : DependsOn Y (D i ∩ H i) :=
    above_on _ _ ((average_scope _ _ hs).mono
      (Set.union_subset Set.Subset.rfl (Set.subset_inter (hi.core.trans hi.patch) hi.ring)))
  have hh := h₂ Y hy hm ((mul_lt_mul_iff_right₀ (half_pos ha)).mp ((high_cost hx _ _ _).trans_lt he))
  have hl := h₁ _ (hy.complement.mul hx) (fun _ _ h =>
    congrArg₂ (· * ·) (congrArg (1 - ·) ((hm.mono Set.inter_subset_left) h)) (hs h))
    ((low_cost hi hx hs (half_pos ha)).trans_lt (half_lt_self ha))
  exact (split_cost _ hx hy).trans_lt ((add_lt_add hh hl).trans_eq (add_halves ε))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward
end
