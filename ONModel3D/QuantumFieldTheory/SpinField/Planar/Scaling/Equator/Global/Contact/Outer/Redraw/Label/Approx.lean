module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Redraw.Label.Event
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-! # Mean absolute approximation by two finite labels -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Redraw

open MeasureTheory Filter Set
open scoped Classical ENNReal Topology symmDiff

variable {Ω : Type*} {m₁ m₂ : MeasurableSpace Ω}
variable {μ : @Measure Ω (m₁ ⊔ m₂)} [IsFiniteMeasure μ]

namespace Label

theorem measurable_eval (a : Label m₁) (b : Label m₂)
    (g : Fin a.size × Fin b.size → ℝ) :
    Measurable[m₁ ⊔ m₂] (fun x => g (a.read x,b.read x)) := by
  intro s _
  exact a.event_measurable b (g ⁻¹' s)

theorem integrable_eval (a : Label m₁) (b : Label m₂) (g : Fin a.size × Fin b.size → ℝ) :
    Integrable (fun x => g (a.read x,b.read x)) μ := by
  let _ : MeasurableSpace Ω := m₁ ⊔ m₂
  refine Integrable.of_bound (a.measurable_eval b g).aestronglyMeasurable
    (∑ i, ‖g i‖) (Filter.Eventually.of_forall fun x => ?_)
  exact Finset.single_le_sum (fun i _ => norm_nonneg (g i)) (Finset.mem_univ (a.read x,b.read x))

end Label

private def hit (s : Set Ω) : Ω → ℝ := s.indicator (fun _ => 1)

private theorem hit_integrable {s : Set Ω} (hs : MeasurableSet[m₁ ⊔ m₂] s) :
    Integrable (hit s) μ := by
  let _ : MeasurableSpace Ω := m₁ ⊔ m₂
  exact (integrable_const (1 : ℝ)).indicator hs

omit [IsFiniteMeasure μ] in
private theorem hit_distance {s t : Set Ω} (hs : MeasurableSet[m₁ ⊔ m₂] s)
    (ht : MeasurableSet[m₁ ⊔ m₂] t) :
    (∫ x, |hit s x - hit t x| ∂μ) = μ.real (t ∆ s) := by
  let _ : MeasurableSpace Ω := m₁ ⊔ m₂
  have he : (fun x => |hit s x - hit t x|) = hit (t ∆ s) := by
    funext x
    by_cases hx : x ∈ s <;> by_cases hy : x ∈ t <;>
      simp [hit, Set.indicator, Set.mem_symmDiff, hx, hy]
  rw [he]
  exact integral_indicator_one (ht.symmDiff hs)

private theorem approx_simple (F : @SimpleFunc Ω (m₁ ⊔ m₂) ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (a : Label m₁) (b : Label m₂) (g : Fin a.size × Fin b.size → ℝ),
      (∫ x, |F x - g (a.read x,b.read x)| ∂μ) < ε := by
  let _ : MeasurableSpace Ω := m₁ ⊔ m₂
  let η := ε / (1 + ∑ c : F.range, |c.val|)
  have hn : 0 ≤ ∑ c : F.range, |c.val| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hη : 0 < η := div_pos hε (add_pos_of_pos_of_nonneg one_pos hn)
  let S (c : F.range) := F ⁻¹' {c.val}
  have hS (c : F.range) : MeasurableSet (S c) := F.measurable (measurableSet_singleton _)
  choose T hT hδ using fun c => grid_approx (μ := μ) (hS c)
    (ENNReal.ofReal_pos.mpr hη)
  obtain ⟨a,b,A,hA⟩ := grid_family T hT
  let g (y : Fin a.size × Fin b.size) : ℝ := ∑ c : F.range, c.val * (A c).indicator (fun _ => 1) y
  refine ⟨a,b,g,?_⟩
  have hTm (c : F.range) : MeasurableSet (T c) := by
    rw [hA c]
    exact a.event_measurable b (A c)
  have hF (x : Ω) : F x = ∑ c : F.range, c.val * hit (S c) x := by
    let c : F.range := ⟨F x,F.mem_range_self x⟩
    rw [Finset.sum_eq_single c]
    · have hx : x ∈ S c := rfl
      simp only [hit, indicator_of_mem hx, mul_one, c]
    · intro d _ hd
      have hx : x ∉ S d := fun he => hd (Subtype.ext (show F x = d.val from he).symm)
      simp only [hit, indicator_of_notMem hx, mul_zero]
    · simp
  have hg (x : Ω) : g (a.read x,b.read x) = ∑ c : F.range, c.val * hit (T c) x := by
    apply Finset.sum_congr rfl
    intro c _
    rw [hA c]
    rfl
  have hint (c : F.range) :
      Integrable (fun x => |c.val| * |hit (S c) x - hit (T c) x|) μ :=
    ((hit_integrable (hS c)).sub (hit_integrable (hTm c))).abs.const_mul _
  have hsum (x : Ω) : |F x - g (a.read x,b.read x)| ≤
      ∑ c : F.range, |c.val| * |hit (S c) x - hit (T c) x| := by
    rw [hF x, hg x, ← Finset.sum_sub_distrib]
    simp only [← mul_sub]
    exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp only [abs_mul])
  have hlt (c : F.range) : μ.real (T c ∆ S c) ≤ η := by
    have h := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top (hδ c)
    rw [ENNReal.toReal_ofReal hη.le] at h
    exact h.le
  calc
    _ ≤ ∫ x, ∑ c : F.range, |c.val| * |hit (S c) x - hit (T c) x| ∂μ :=
      integral_mono ((F.integrable_of_isFiniteMeasure (μ := μ)).sub
        (a.integrable_eval b g)).abs (integrable_finsetSum _ fun c _ => hint c) hsum
    _ = ∑ c : F.range, |c.val| * μ.real (T c ∆ S c) := by
      rw [integral_finsetSum _ (fun c _ => hint c)]
      apply Finset.sum_congr rfl
      intro c _
      rw [integral_const_mul, hit_distance (hS c) (hTm c)]
    _ ≤ ∑ c : F.range, |c.val| * η :=
      Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hlt c) (abs_nonneg _)
    _ < ε := by
      rw [← Finset.sum_mul]
      dsimp only [η]
      rw [← mul_div_assoc, div_lt_iff₀ (add_pos_of_pos_of_nonneg one_pos hn)]
      nlinarith only [hε]

theorem label_approx {f : Ω → ℝ} (hm : Measurable[m₁ ⊔ m₂] f) (hf : Integrable f μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (a : Label m₁) (b : Label m₂) (g : Fin a.size × Fin b.size → ℝ),
      (∫ x, |f x - g (a.read x,b.read x)| ∂μ) < ε := by
  let _ : MeasurableSpace Ω := m₁ ⊔ m₂
  obtain ⟨n,hn⟩ := ((tendsto_integral_norm_approxOn_sub (μ := μ) hm hf).eventually_lt_const
    (half_pos hε)).exists
  let F := SimpleFunc.approxOn f hm (range f ∪ {0}) 0 (by simp) n
  have hF : (∫ x, |f x - F x| ∂μ) < ε/2 := by
    simpa only [F, Real.norm_eq_abs, abs_sub_comm] using hn
  obtain ⟨a,b,g,hg⟩ := approx_simple (m₁ := m₁) (m₂ := m₂) (μ := μ) F (half_pos hε)
  refine ⟨a,b,g,?_⟩
  have hFi := F.integrable_of_isFiniteMeasure (μ := μ)
  have hgi := a.integrable_eval (μ := μ) b g
  refine (integral_mono (hf.sub hgi).abs ((hf.sub hFi).abs.add (hFi.sub hgi).abs)
    (fun x => abs_sub_le _ (F x) _)).trans_lt ?_
  rw [integral_add' (hf.sub hFi).abs (hFi.sub hgi).abs]
  simp only [Pi.sub_apply]
  linarith only [hF,hg]

/-- A finite family of entries can use the same two labels. -/
theorem label_family {K : Type*} [Fintype K] {f : K → Ω → ℝ}
    (hm : ∀ k, Measurable[m₁ ⊔ m₂] (f k)) (hf : ∀ k, Integrable (f k) μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (a : Label m₁) (b : Label m₂) (g : K → Fin a.size × Fin b.size → ℝ),
      (∑ k, ∫ x, |f k x - g k (a.read x,b.read x)| ∂μ) < ε := by
  let η := ε / ((Fintype.card K : ℝ) + 1)
  have hn : 0 ≤ (Fintype.card K : ℝ) := Nat.cast_nonneg _
  have hη : 0 < η := div_pos hε (add_pos_of_nonneg_of_pos hn one_pos)
  choose a b g hg using fun k => label_approx (hm k) (hf k) hη
  refine ⟨Label.combine a, Label.combine b,
    fun k x => g k (Label.select a x.1 k, Label.select b x.2 k), ?_⟩
  simp only [Label.select_read]
  refine (Finset.sum_le_sum fun k _ => (hg k).le).trans_lt ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  dsimp only [η]
  rw [← mul_div_assoc, div_lt_iff₀ (add_pos_of_nonneg_of_pos hn one_pos)]
  nlinarith only [hε]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Redraw
end
