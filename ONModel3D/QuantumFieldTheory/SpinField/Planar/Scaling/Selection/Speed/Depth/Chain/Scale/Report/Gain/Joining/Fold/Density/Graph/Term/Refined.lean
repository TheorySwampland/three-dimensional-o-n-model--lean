module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Term.Linear

/-! When at least one leg is touched, the point changes unit while its insertion sphere remains unchanged. The projection therefore uses the same two signed layers on either side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Term

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1536

open Network MeasureTheory
open Network.Flow (Frame Wide Hulled Sphere Tuning Weight)
open Flow.Room (tag)
open scoped Classical

variable {κ : Type} {F : Frame κ} {p : Hulled} {α : Wide}

open Fold.Time (Timed Placed)
variable {r r' : ℕ} {ι : Type} [Fintype ι] {o : F.Tables}
    {τ σ : ℝ} {j : ℤ} {T : F.Tables} {c : Fin r'}
    {E₀ E : ι → F.Quantity o (Frame.Place r)} {Y₀ Y : F.Quantity o (Frame.Place r')}
    {K : F.Quantity o (Pair F)}
    {d e : Sphere → ℝ} {u : ι → ℝ} {k : ι → Fin r}
    {h₀ : ∀ i, Placed τ (E₀ i)} {h : ∀ i, Placed τ (E i)}
    {g₀ : Placed σ Y₀} {g : Placed σ Y}

def ordinary (F : Frame κ) (α : Wide) :=
  mask F α (F.placed 1) ({p | F.touched p = 0}.indicator 1)

def changed (F : Frame κ) (α : Wide) (m : ℕ) (θ : ℝ) :=
  mask F α ((F.placed 1).pull (F.yielded m) (F.measurable_yielded m))
    ({p | F.touched p = 0}ᶜ.indicator fun p => θ⁻¹^(F.touched p-1))

theorem measurable_count (F : Frame κ) : Measurable (count F) :=
  F.measurable_touched.comp tag_measurable

theorem measurable_altered (F : Frame κ) (m : ℕ) : Measurable (altered F m) :=
  (measurable_fst.comp ((F.measurable_yielded m).comp tag_measurable)).prodMk measurable_snd

theorem measurable_ordinary (F : Frame κ) (α : Wide) : Measurable (ordinary F α) :=
  measurable_mask F α _ (measurable_one.indicator
    (F.measurable_touched (measurableSet_singleton 0)))

theorem measurable_changed (F : Frame κ) (α : Wide) (m : ℕ) (θ : ℝ) :
    Measurable (changed F α m θ) :=
  measurable_mask F α _ (((measurable_from_nat (f := fun n => θ⁻¹^(n-1))).comp
    F.measurable_touched).indicator (F.measurable_touched (measurableSet_singleton 0)).compl)

theorem ordinary_support (h : ordinary F α p ≠ 0) : count F p = 0 := by
  have he := mask_support h
  exact Set.mem_of_indicator_ne_zero he

theorem changed_support {m : ℕ} {θ : ℝ} (h : changed F α m θ p ≠ 0) : count F p ≠ 0 := by
  have he := mask_support h
  exact Set.mem_of_indicator_ne_zero he

theorem refined_apply {r : ℕ} {E : F.Quantity o (Frame.Place r)}
    (h : Placed τ E) (m : ℕ) (θ : ℝ) (S : F.Quantity o ℕ) (hS : S.weight = Weight.one)
    (he : E.weight = F.placed r) (T : F.Tables) (α : Wide) (j : ℤ)
    (k : Fin r) (p : Hulled) :
    row (Time.refined h m θ S hS) T α j k p =
      ordinary F α p * row h T α j k p + changed F α m θ p *
        (row h T α j k (altered F m p) * S.map T (α,count F p-1)) := by
  rw [row,Time.refined]
  erw [added_apply,Fintype.sum_bool]
  refine congrArg₂ (· + ·) ?_ ?_
  · change (h.scale (F.placed r) ({p | F.touched p = 0}.indicator 1)
      (measurable_one.indicator (F.measurable_touched (measurableSet_singleton 0)))).map T (α,j,place p k) = _
    rw [scale_apply,he]
    rfl
  change (((h.pull (F.yielded m) (F.measurable_yielded m)).weigh
    (S.pull (fun p => F.touched p - 1) ((measurable_from_nat (f := fun n => n-1)).comp
      F.measurable_touched)) (Flow.Symbol.pull_one hS _ _)).scale (F.placed r)
      ({p | F.touched p = 0}ᶜ.indicator fun p => θ⁻¹^(F.touched p-1))
      (((measurable_from_nat (f := fun n => θ⁻¹^(n-1))).comp F.measurable_touched).indicator
        (F.measurable_touched (measurableSet_singleton 0)).compl)).map T (α,j,place p k) = _
  rw [scale_apply,weigh_apply,pull_apply,symbol_apply]
  change cost F α (E.weight.pull (F.yielded m) (F.measurable_yielded m)) _ _ _ * _ = _
  rw [he]
  rfl

theorem Projects.refined (h₁ : Projects T α j d e u k c h g)
    (m : ℕ) (θ : ℝ) (S : F.Quantity o ℕ) (hS : S.weight = Weight.one)
    (he : ∀ i, (E i).weight = F.placed r) (hy : Y.weight = F.placed r') :
    Projects T α j d e u k c (fun i => Time.refined (h i) m θ S hS)
      (Time.refined g m θ S hS) := by
  intro p
  have hu := h₁.scaled (altered F m p) (changed F α m θ p) (S.map T (α,count F p-1)) 1
  simp only [mul_one] at hu
  simp only [refined_apply _ _ _ _ _ hy,refined_apply _ _ _ _ _ (he _),mul_add,
    add_mul,Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) (h₁.scale p _) hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Term
end
