module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Sample

/-! Information estimates using just the expected total mass of
bridges missing the true record. The full-lattice statement is
obtained using only finite graphs, with no limiting bridge required. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open NonGaussian (boxSum betaChi)
open NonGaussian.Threshold (betaChi_pos boxSum_pos)
open Ramp.White (Tag labels)
open Ramp (Panel)
open UniqueCFT.Entropy (cmi)
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)

variable {c : Site} {r m : ℕ} {Λ J S U V : Finset Site} {H N M T D C ν P Q X : ℝ}
    {μ : ProbabilityMeasure (SpinConfiguration 2)}
    {Ω : Type} [MeasurableSpace Ω] {ρ : ProbabilityMeasure Ω}

theorem control_subset {U' V' : Finset Site} (hU : U ⊆ U') (hV : V ⊆ V')
    (hh : 1 ≤ H) {F : Site → Site → ℝ} (hf : ∀ x y, 0 ≤ F x y) :
    control C D M m r H Q U V F ≤ control C D M m r H Q U' V' F := by
  have he : (∑ x ∈ U, ∑ y ∈ V, F x y) ≤ ∑ x ∈ U', ∑ y ∈ V', F x y := by
    refine le_trans (b := ∑ x ∈ U, ∑ y ∈ V', F x y) ?_ ?_
    · exact sum_le_sum fun x _ => sum_le_sum_of_subset_of_nonneg hV (fun y _ _ => hf x y)
    exact sum_le_sum_of_subset_of_nonneg hU fun x _ _ => sum_nonneg fun y _ => hf x y
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left he (by positivity))
    le_rfl) (mul_nonneg (by norm_num) (coefficient_nonneg ..))

/-- The common probability space can choose both auxiliary
panels as well as the base labels and the exact record. -/
theorem finite_mean (a : Calibration μ D C ν) (s : Scale D C ν N M m)
    (g : Ramp.Gap c r J) (hw : 1 / g.width ≤ N) (hr : 8*N ≤ r)
    (σ : SpinConfiguration 2) (hx : 0 < X) (hp : T / X ≤ M / boxSum μ r)
    (L R : Ω → Panel) (Y : Ω → Finset Tag) (A : Ω → Finset Site)
    (hl : ∀ t, (L t).Fits g.left.band T) (hu : ∀ t, (R t).Fits g.right.band T)
    (hv : ∀ t, Limited (Y t) T)
    (h₁ : ∀ t, Disjoint (Y t) (tags (L t))) (h₂ : ∀ t, Disjoint (Y t) (tags (R t)))
    (hs : ∀ t, A t ⊆ Λ) (hd : ∀ t, ∀ j ∈ Y t, j.1 ∈ Λ)
    (ht : move c (box (4*r)) ⊆ Λ) (hh : 1 ≤ H)
    (ho : ∀ t, ∃ K : Finset (Site × Site), A t = K.biUnion rect ∧ (K.card : ℝ) ≤ Q)
    (hP : 0 ≤ P) (w : Mean μ ρ g.left.band g.right.band A Λ r P)
    (hi : Integrable (fun t => cmi (Ramp.White.H (volumeLaw betaChi Λ 0 σ) X)
      (L t).read (labels (A t) (Y t)) (R t).read) ρ.toMeasure) :
    (∫ t, cmi (Ramp.White.H (volumeLaw betaChi Λ 0 σ) X)
      (L t).read (labels (A t) (Y t)) (R t).read ∂ρ.toMeasure) ≤ loss C D M m H P Q := by
  refine sampled_miss C D M m hh hP w hi fun t => ?_
  refine (finite_cross_scaled a s g hw hr σ hx hp (hl t) (hu t) (hv t) (h₁ t) (h₂ t)
    (hs t) (hd t) ht hh (ho t)).trans ?_
  exact control_subset (hl t).1 (hu t).1 hh fun x y => (miss_bounds a.free _ x y _).1

/-- Only finite-graph mean avoidance is required. In particular
the path measure itself need not have a limit along the exhaustion. -/
theorem whole_mean (a : Calibration μ D C ν) (s : Scale D C ν N M m)
    (g : Ramp.Gap c r J) (hw : 1 / g.width ≤ N) (hr : 8*N ≤ r)
    (L R Y : Ω → Panel) (A : Ω → Finset Site)
    (hl : ∀ t, (L t).Fits g.left.band M) (hu : ∀ t, (R t).Fits g.right.band M)
    (hv : ∀ t, (Y t).Fits U M) (hU : U ⊆ g.middle)
    (ha : ∀ t, A t ⊆ U)
    (hh : 1 ≤ H)
    (ho : ∀ t, ∃ K : Finset (Site × Site), J ∪ A t = K.biUnion rect ∧ (K.card : ℝ) ≤ Q)
    (hP : 0 ≤ P) (w : ∃ᶠ Λ in atTop, Mean μ ρ g.left.band g.right.band
      (fun t => J ∪ A t) Λ r P)
    (hi : Integrable (fun t => g.cross (Ramp.White.table a.free (boxSum μ r))
      (L t) (R t) (Y t) (A t)) ρ.toMeasure) :
    (∫ t, g.cross (Ramp.White.table a.free (boxSum μ r))
      (L t) (R t) (Y t) (A t) ∂ρ.toMeasure) ≤ loss C D M m H P Q := by
  have hs (t) : J ∪ A t ⊆ J ∪ U := union_subset_union (Subset.refl J) (ha t)
  refine sampled_limit a.free C D M m hh hP hs w hi (fun t z hz => ?_)
  rw [cross_excess _ _ _ (hl t).1 (hu t).1] at hz
  have he := excess_limit a.free (boxSum μ r) (L t).read (background (J ∪ A t) (Y t)) (R t).read
  filter_upwards [he.eventually (lt_mem_nhds hz),eventually_ge_atTop (L t).support,
    eventually_ge_atTop (R t).support,eventually_ge_atTop (Y t).support,
    eventually_ge_atTop (J ∪ A t),eventually_ge_atTop (move c (box (4*r)))]
      with Λ h l u v hΛ ht
  rw [excess_free μ g (hl t).1 (hu t).1 ((hv t).1.trans hU) l u v hΛ] at h
  have hb := finite_info_base l u (panel (Y t) (boxSum μ r) v) a s g hw hr (hl t) (hu t)
    (panel_nonneg (Y t) _ v)
    (panel_price (Y t) _ v (boxSum_pos a.free _) s.price (hv t)) ht hh (ho t)
  refine (h.trans_le hb).trans_le ?_
  exact control_subset (hl t).1 (hu t).1 hh fun x y => (miss_bounds a.free _ x y _).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge
