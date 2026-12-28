module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Window

/-! Distance formulation of the moving-window estimate. The comparison
uses the same fixed field at every offset. Only continuity at each
fixed field, in the topology of laws, is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Window

open Critical Critical.Interaction MeasureTheory NonGaussian Orbit Filter Set
open Selection.Speed (spacing)
open scoped Topology Classical

def far (Y : ℝ → FieldLaw 2) (F : Set (FieldLaw 2)) (d : FieldLaw 2 → FieldLaw 2 → ℝ)
    (L ε : ℝ) : Set ℝ :=
  {t | ε ≤ ⨅ μ : F, ⨆ u : Icc (-L) L, d (Y (t + u.val)) μ.val}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {m δ D : FieldLaw 2 → ℝ} {r L ε : ℝ} {d : FieldLaw 2 → FieldLaw 2 → ℝ}

theorem far_subset (Y : ℝ → FieldLaw 2) (F : Set (FieldLaw 2)) (hL : 0 ≤ L) (he : 0 < ε)
    (hd : ∀ P Q, 0 ≤ d P Q) :
    far Y F d L ε ⊆ outside Y F (fun μ => {P | d P μ < ε / 2}) L := by
  have : Nonempty (Icc (-L) L) := ⟨⟨0, neg_nonpos.mpr hL, hL⟩⟩
  intro t ht μ hμ
  let f (Q : F) := ⨆ u : Icc (-L) L, d (Y (t + u.val)) Q.val
  have hb : BddBelow (range f) :=
    ⟨0, forall_mem_range.mpr fun _ => Real.iSup_nonneg fun _ => hd _ _⟩
  have hl : ε ≤ f ⟨μ, hμ⟩ := le_trans ht (ciInf_le hb ⟨μ, hμ⟩)
  by_contra! h
  apply (half_lt_self he).not_ge
  exact hl.trans (ciSup_le fun u => (h _ (abs_le.mpr u.property) : d _ μ < ε / 2).le)

private theorem sup_mono_zero {α : Type*} {l : Filter α} {t₀ : ℝ} {f g : α → ℝ → ℝ}
    (hg : Tendsto (fun i => ⨆ t : Ici t₀, g i t) l (𝓝 0))
    (hb : ∀ᶠ i in l, ∀ t, 0 ≤ f i t ∧ f i t ≤ g i t ∧ g i t ≤ 1) :
    Tendsto (fun i => ⨆ t : Ici t₀, f i t) l (𝓝 0) := by
  have : Nonempty (Ici t₀) := ⟨⟨t₀, le_rfl⟩⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg ?_ ?_
  · exact hb.mono fun _ hi => Real.iSup_nonneg fun _ => (hi _).1
  · filter_upwards [hb] with i hi
    have hu : BddAbove (range fun t : Ici t₀ => g i t) :=
      ⟨1, forall_mem_range.mpr fun _ => (hi _).2.2⟩
    exact ciSup_le fun t => (hi _).2.1.trans (le_ciSup hu t)

/-- The order of infimum and supremum enforces a single law for the
entire window. No metric on the ambient space of all laws is required. -/
theorem distance_density_zero (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hi : Increment (clusterLaws ν S p) (timeAct p) m δ)
    (hu : UpperSemicontinuousOn m (clusterLaws ν S p))
    (a : Axis (clusterLaws ν S p) (timeAct p) δ D r)
    (hd : ∀ P Q, 0 ≤ d P Q)
    (hc : ∀ μ ∈ fixed (clusterLaws ν S p) (timeAct p),
      Tendsto (fun P => d P μ) (𝓝 μ) (𝓝 0))
    (hL : 0 ≤ L) (he : 0 < ε) (t₀ : ℝ) :
    let Y := law ν S (probeUnit ν S p) ∘ spacing
    let A := far Y (fixed (clusterLaws ν S p) (timeAct p)) d L ε
    Tendsto (fun T : ℝ => ⨆ t : Ici t₀, volume.real (Icc t.val (t.val + T) ∩ A) / T)
      atTop (𝓝 0) ∧
    ∀ s : ℝ, 0 < s →
      Tendsto (fun n : ℕ => ⨆ t : Ici t₀, count A s t n / n) atTop (𝓝 0) := by
  intro Y A
  let F := fixed (clusterLaws ν S p) (timeAct p)
  let U (μ : FieldLaw 2) := {P | d P μ < ε / 2}
  have hU : ∀ μ ∈ F, U μ ∈ 𝓝 μ := fun μ hμ => (hc μ hμ).eventually_lt_const (half_pos he)
  obtain ⟨ht, hs⟩ := density_zero hν hS hp hi hu a hU L t₀
  let B := outside Y F U L
  have hab : A ⊆ B := far_subset Y F hL he hd
  constructor
  · refine sup_mono_zero (f := fun T t => length A t T / T)
      (g := fun T t => length B t T / T) ht ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    intro t
    refine ⟨div_nonneg measureReal_nonneg hT.le,
      div_le_div_of_nonneg_right (measureReal_mono (inter_subset_inter_right _ hab)
        (measure_ne_top_of_subset inter_subset_left measure_Icc_lt_top.ne)) hT.le, ?_⟩
    rw [div_le_iff₀ hT, one_mul]
    refine (measureReal_mono inter_subset_left measure_Icc_lt_top.ne).trans_eq ?_
    rw [Real.volume_real_Icc_of_le (le_add_of_nonneg_right hT.le), add_sub_cancel_left]
  · intro s h
    refine sup_mono_zero (f := fun n t => count A s t n / n)
      (g := fun n t => count B s t n / n) (hs s h) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    intro t
    have ht' : count A s t n ≤ count B s t n := by
      rw [count_card, count_card, Nat.cast_le]
      apply Finset.card_le_card
      intro i hi'
      obtain ⟨hi₁, hi₂⟩ := Finset.mem_filter.mp hi'
      exact Finset.mem_filter.mpr ⟨hi₁, hab hi₂⟩
    refine ⟨?_, div_le_div_of_nonneg_right ht' (Nat.cast_nonneg _),
      (div_le_one (Nat.cast_pos.mpr hn)).mpr (count_le B s t n)⟩
    rw [count_card]
    positivity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Window
end
