module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Profile.Quiet

/-! Uniform smallness of the planar four-point deficit in translated panels. The free exhaustion is taken after the center, side and tolerance are fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Margin

open Filter MeasureTheory Threshold Bridge
open Bridge.Prediction (observedSites mem_observedSites region mem_region)
open Bridge.Chain (flat mag probe damage family)
open Bridge.Chain.Projection (shortage)
open Relative (points duration duration_pos)
open Relative.Probe (frame frame_span lifted_points frame_outside frame_inside points_in points_total)
open Critical (Spacing)
open StatisticalMechanics.PhaseDiagram (spinTwoPoint)
open StatisticalMechanics.PhaseDiagram.XY (freeState freeLaw)
open scoped Topology ENNReal Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {F : Spacing → SpinConfiguration 2 → Field 2} {Λ : Finset Site}
    {q : ↥Λ → ℝ} {D Y : Finset ↥Λ} {a b : ↥Λ} {o z x y : Site}
    {i j d k n L R : ℕ} {ρ c C γ : ℝ}
local notation "G" => freeGraph betaChi_pos.le Λ

theorem shift (hν : IsFreeBoundaryState betaChi ν) (b : Site) (o z x y : Site) :
    Bridge.deficit ν (b+o) (b+z) (b+x) (b+y) = Bridge.deficit ν o z x y := by
  have h₁ := Average.deficit_shift hν (b+o) (z-o) (x-o) (y-o)
  have h₂ := Average.deficit_shift hν o (z-o) (x-o) (y-o)
  simp only [add_assoc,add_sub_cancel] at h₁ h₂
  exact h₁.trans h₂.symm

theorem frame_le (hν : IsFreeBoundaryState betaChi ν) (o : Site) (i : ℕ) :
    quad (frame o i) (Bridge.deficit ν) ≤ quad (box (16*2^i)) (Bridge.deficit ν) := by
  have hn (u v w a) : 0 ≤ Bridge.deficit ν u v w a := by
    rw [StatisticalMechanics.free_unique hν free_at_chi]
    exact deficit_nonneg betaChi_pos.le ..
  have hS := frame_outside o i
  have mono {f g : Site → ℝ} (hg : ∀ i, 0 ≤ g i) (hb : ∀ i, f i ≤ g i) :
      ∑ i ∈ frame o i, f i ≤ ∑ i ∈ region o (16*2^i), g i :=
    (Finset.sum_le_sum fun i _ => hb i).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hS fun i _ _ => hg i)
  refine le_trans (b := quad (region o (16*2^i)) (Bridge.deficit ν)) ?_ ?_
  · exact mono (fun _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hn ..)
      fun _ => mono (fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hn ..)
        fun _ => mono (fun _ => Finset.sum_nonneg fun _ _ => hn ..) fun _ =>
          mono (fun _ => hn ..) fun _ => le_rfl
  simp only [quad,region,Finset.sum_image (add_right_injective o).injOn,shift hν,le_refl]

def bulk (ν : ProbabilityMeasure (SpinConfiguration 2)) (i : ℕ) :=
  (↑(2^i:ℕ):ℝ)^3 * boxSum ν (2^i)

theorem bulk_pos (hν : IsFreeBoundaryState betaChi ν) (i : ℕ) : 0 < bulk ν i :=
  mul_pos (by positivity) (boxSum_pos hν _)

/-- Selection is checked at the base scale before enlarging the panel. -/
theorem tiny_on {P : ℕ → Prop} (hν : IsFreeBoundaryState betaChi ν)
    (hq : Long.Profile.Quiet ν P) (j : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, P n → ∀ o : Site, ∀ᶠ Λ : Finset Site in atTop, ∀ D : Finset ↥Λ,
      points D = frame o (n+j) →
      shortage (freeGraph betaChi_pos.le Λ) (flat D) 1 ≤ ε * (bulk ν (n+j))^2 := by
  filter_upwards [hq j 16 (by decide) ε he] with n ht hn b
  have hv : quad (box (16*2^(n+j))) (Bridge.deficit ν)/(bulk ν (n+j))^2 < ε := ht hn
  have hx := (frame_le hν b (n+j)).trans_lt ((div_lt_iff₀ (sq_pos_of_pos (bulk_pos hν (n+j)))).mp hv)
  filter_upwards [(quad_limit hν (frame b (n+j))).eventually (gt_mem_nhds hx)] with Ω hΩ T hT
  rw [← hT,gap_eq] at hΩ
  linarith only [hΩ,mul_nonneg he.le (sq_nonneg (bulk ν (n+j)))]

theorem tiny (hν : IsFreeBoundaryState betaChi ν) (hF : IsNormalized ν F)
    (hW : VanishingFourth ν F) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, ∀ o : Site, ∀ᶠ Λ : Finset Site in atTop, ∀ D : Finset ↥Λ,
      points D = frame o i →
      shortage (freeGraph betaChi_pos.le Λ) (flat D) 1 ≤ ε * (bulk ν i)^2 :=
  (tiny_on hν (Long.Profile.Quiet.of_vanishing hν hF hW (fun _ => True)) 0 he).mono
    fun _ h => h trivial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Margin
end
