module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Recurrence.Test
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.CutBound

/-! The countable tests recover a uniform statement for every pair
of centers. Shrinking the support and the output tolerance first
permits moving each center to a dense sequence. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Recurrence

open Critical Filter Collision TopologicalSpace QFTInfra.Foundation
open FirstZero.Return (Tail)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)
open scoped Topology

variable {k : ℕ} {x y : Point 2} {b ε : ℝ}

theorem small_bumps {μ : FieldLaw 2} (h : MixedLimit μ k x y b) (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ f g : Fin k → RealTest, (∀ i, IsUnitBumpAt (f i) x r) →
      (∀ i, IsUnitBumpAt (g i) y r) →
      dist (moment μ (List.ofFn f) (List.ofFn g)) (b : ℂ) < ε := by
  by_contra! hn
  choose f g hf hg hbad using fun n => hn (Rotation.radius n) (Rotation.radius_pos n)
  have ht := h (fun i n => f n i) (fun i n => g n i)
    (fun i => Split.concentrates_of_bumps Rotation.radius_tendsto fun n => hf n i)
    (fun i => Split.concentrates_of_bumps Rotation.radius_tendsto fun n => hg n i)
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp ht ε he).exists
  exact (hbad n).not_gt hn

theorem uniform_bumps {F : Tail → FieldLaw 2} {U : Tail} {V : ℕ → Tail} {L : Filter ℕ}
    (hv : ∀ i, Tendsto (test F i ∘ V) L (𝓝 (test F i U)))
    (h : MixedLimit (normalized (F U)) k x y b) (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in L, ∀ f g : Fin k → RealTest, (∀ i, IsUnitBumpAt (f i) x r) →
      (∀ i, IsUnitBumpAt (g i) y r) →
      dist (moment (normalized (F (V n))) (List.ofFn f) (List.ofFn g)) (b : ℂ) < ε := by
  obtain ⟨m, hm⟩ := (Rotation.radius_tendsto.eventually_lt_const (half_pos he)).exists
  have hm' := Rotation.radius_pos m
  obtain ⟨l, hl⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq ℂ) (b : ℂ) _ (half_pos hm')
  obtain ⟨δ, hδ, hd⟩ := small_bumps h (half_pos hm')
  obtain ⟨n, hn⟩ := (Rotation.radius_tendsto.eventually_lt_const (half_pos hδ)).exists
  have hn' := Rotation.radius_pos n
  obtain ⟨i, hi⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq (Point 2)) x _ (half_pos hn')
  obtain ⟨j, hj⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq (Point 2)) y _ (half_pos hn')
  have hU : U ∈ selected F (k, i, j, n, l, m) := by
    apply mem_window.mpr
    intro f g hf hg
    have h₁ := hd f g
      (fun a => Rotation.recenter (hf a) (by rw [dist_comm]; linarith only [hi, hn, hn']))
      (fun a => Rotation.recenter (hg a) (by rw [dist_comm]; linarith only [hj, hn, hn']))
    exact (dist_triangle _ _ _).trans ((add_lt_add h₁ hl).le.trans_eq (add_halves _))
  refine ⟨Rotation.radius n / 2, half_pos hn', ?_⟩
  filter_upwards [eventually_mem hv _ hU] with a ha f g hf hg
  have h₂ := mem_window.mp ha f g
    (fun u => Rotation.recenter (hf u) (by linarith only [hi]))
    (fun u => Rotation.recenter (hg u) (by linarith only [hj]))
  rw [dist_comm] at hl
  exact (dist_triangle _ _ _).trans_lt ((add_le_add h₂ hl.le).trans_lt (by linarith only [hm, hm']))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Recurrence
