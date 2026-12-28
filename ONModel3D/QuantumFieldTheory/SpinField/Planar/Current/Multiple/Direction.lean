module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple.Derivative

/-!
# Linearity in every direction

Send one width to zero while the others are fixed. The remaining
functional does not know this direction, and the limiting state is
linear in it. The common limit therefore expands along the three axes.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Stress Stress.Geometry Stress.Insertion Stress.Insertion.Radial
open Scaling NonGaussian MeasureTheory QFTInfra.Field.CorrelationFunction
open scoped RealInnerProductSpace
open Metric Function Filter
open Current.SpinOne (spinState spinLimit spinState_tendsto spinLimit_linear)
open scoped ContDiff Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S₀ : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}
    {B : ℝ} {C S : Type} [Fintype C] [Fintype S] [DecidableEq C]
    {v : C → Point 2} {x : C ⊕ S → Point 2}

/-- The limiting kernel for spins and unit directions. -/
def value (K : Kernel 2) (Δ B : ℝ) (l : S → Fin 2) (v : C → Point 2) (x : C ⊕ S → Point 2) : ℝ :=
  limitOf K Δ B l [] v x

omit [Fintype C] [DecidableEq C] in
theorem widths_lower [Finite C] (c : C) {w : C → ℝ} (hw : ∀ c, 0 < w c) {a : ℝ} (ha : 0 < a) :
    ∃ δ > 0, δ ≤ a ∧ ∀ c, δ ≤ w c := by
  have : Nonempty C := ⟨c⟩
  obtain ⟨m, hm⟩ := Finite.exists_min w
  exact ⟨min a (w m), lt_min ha (hw m), min_le_left _ _, fun c => (min_le_right _ _).trans (hm c)⟩

private theorem vector_direction (q : ℝ) (v : C → Point 2) (w : C → ℝ) (l : S → Fin 2) (c : C)
    (u : Point 2) (x : C ⊕ S → Point 2) :
    exteriorVector K Δ B q (update v c u) w l c x = exteriorVector K Δ B q v w l c x := by
  have h : offset S q (update v c u) w c = offset S q v w c := by
    funext k
    rcases k with ⟨d, b⟩ | s
    · simp only [offset, Sum.elim_inl, update_of_ne d.2]
    · rfl
  rw [exteriorVector, exteriorVector, h]

/-- Contract one pair at fixed small widths of the others. The same
exterior chart serves every derivative and every direction. -/
theorem contract_one (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀)
    (h : IsConformalScalingLimit ν S₀ z μ M W K Δ) (B : ℝ) (l : S → Fin 2)
    (hv : ∀ c, radius (v c) = 1) (hx : Injective x) (c : C) :
    ∃ q > 0, ∀ᶠ w in small C, Exterior (frame S q c x + offset S q v w c) ∧
      ∀ (L : List (C ⊕ S → Point 2)) (u : Point 2), radius u = 1 →
        Tendsto (fun t => along L (packed K Δ B (update v c u) (update w c t) l) x) (𝓝[>] 0)
          (𝓝 ⟪along L (exteriorVector K Δ B q v w l c) x, spinLimit K Δ B u⟫) := by
  obtain ⟨a, R, ha, ha', _, hs⟩ := compact_apart (isCompact_singleton (x := x)) (by simpa using hx)
  obtain ⟨hxa, hxR⟩ := hs x rfl
  have hq : 0 < (8*a)⁻¹ := by positivity
  refine ⟨(8*a)⁻¹, hq, small_iff.mpr ⟨a, ha, fun w hw => ?_⟩⟩
  obtain ⟨δ, hδ, hδa, hδw⟩ := widths_lower c (fun c => (hw c).1) ha
  have he := (rest_shell (S := S) hv hδ hδa ha' (i := c)
    (fun d _ => ⟨hδw d, by linarith [(hw d).2]⟩) hxa hxR).1.exterior (by positivity)
  refine ⟨he, fun L u hu => ?_⟩
  have hoff : offset S (8*a)⁻¹ (update v c u) w c = offset S (8*a)⁻¹ v w c := by
    funext k
    rcases k with ⟨d, b⟩ | s
    · simp only [offset, Sum.elim_inl, update_of_ne d.2]
    · rfl
  have hw' := tendsto_width hq
  have ht := ((innerSL ℝ (along L (exteriorVector K Δ B (8*a)⁻¹ v w l c) x)).continuous.tendsto
    _).comp ((spinState_tendsto hν hS h B hu).comp hw')
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    (tendsto_nhdsWithin_iff.mp hw').1.eventually_lt_const one_pos] with t ht₀ ht₁
  have hp := packed_along hν hS h hq ht₀ ht₁ B (update v c u) w l c (by rwa [update_self]) L
    (by rwa [hoff])
  have hve : exteriorVector K Δ B (8*a)⁻¹ (update v c u) w l c =
      exteriorVector K Δ B (8*a)⁻¹ v w l c := funext fun y => vector_direction _ v w l c u y
  rw [hve, update_self] at hp
  exact hp.symm

/-- Expansion of one direction along the axes, at every derivative. -/
theorem limitOf_direction (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀)
    (h : IsConformalScalingLimit ν S₀ z μ M W K Δ) (ht : Current.BoundedTwist) (B : ℝ)
    (l : S → Fin 2) (L : List (C ⊕ S → Point 2)) (hv : ∀ c, radius (v c) = 1)
    (hx : Injective x) (c : C) {u : Point 2} (hu : radius u = 1) :
    limitOf K Δ B l L (update v c u) x =
      ∑ i : Fin 3, u i * limitOf K Δ B l L (update v c (axis i)) x := by
  obtain ⟨q, _, hq⟩ := contract_one hν hS h B l hv hx c
  have hd {u : Point 2} (hu : radius u = 1) (d : C) : radius (update v c u d) = 1 := by
    by_cases hdc : d = c
    · subst d
      rwa [update_self]
    · rw [update_of_ne hdc]
      exact hv d
  have hlim {u : Point 2} (hu : radius u = 1) :
      Tendsto (fun w => ⟪along L (exteriorVector K Δ B q v w l c) x, spinLimit K Δ B u⟫)
        (small C) (𝓝 (limitOf K Δ B l L (update v c u) x)) :=
    small_iterated c (limitOf_tendsto hν hS h ht B l L (hd hu) hx) (hq.mono fun w hw => hw.2 L u hu)
  refine tendsto_nhds_unique (hlim hu) ?_
  have hs := tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) =>
    (hlim (radius_axis i)).const_mul (u i)
  refine hs.congr fun w => ?_
  rw [spinLimit_linear hν hS h B hu, inner_sum]
  exact Finset.sum_congr rfl fun i _ => (real_inner_smul_right _ _ _).symm

/-- The multilinear extension from the axes. -/
private def expand (K : Kernel 2) (Δ B : ℝ) (l : S → Fin 2) (x : C ⊕ S → Point 2)
    (v : C → Point 2) : ℝ :=
  ∑ j : C → Fin 3, (∏ c, v c (j c)) * value K Δ B l (fun c => axis (j c)) x

private theorem expand_slot (l : S → Fin 2) (x : C ⊕ S → Point 2) (v : C → Point 2) (c : C) :
    expand K Δ B l x v = ∑ i : Fin 3, v c i * expand K Δ B l x (update v c (axis i)) := by
  simp only [expand, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hp (i : Fin 3) : (∏ d, update v c (axis i) d (j d)) =
      (axis i : Point 2) (j c) * ∏ d : {d // d ≠ c}, v d.val (j d.val) := by
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ c, update_self]
    exact congrArg _ (Finset.prod_congr rfl fun d _ => by rw [update_of_ne d.2])
  have hs : ∑ i : Fin 3, v c i * (axis i : Point 2) (j c) = v c (j c) := by
    simp [axis, Pi.single_apply]
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ c, ← hs, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [hp]; ring

/-- The kernel is the multilinear extension of its values on the axes. -/
theorem value_expand (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀)
    (h : IsConformalScalingLimit ν S₀ z μ M W K Δ) (ht : Current.BoundedTwist) (B : ℝ)
    (l : S → Fin 2) (hv : ∀ c, radius (v c) = 1) (hx : Injective x) :
    value K Δ B l v x = ∑ j : C → Fin 3, (∏ c, v c (j c)) *
      value K Δ B l (fun c => axis (j c)) x := by
  have hall (T : Finset C) : ∀ v : C → Point 2, (∀ c, radius (v c) = 1) →
      (∀ c, c ∉ T → ∃ i, v c = axis i) → value K Δ B l v x = expand K Δ B l x v := by
    induction T using Finset.induction_on with
    | empty =>
      intro v _ hT
      choose j hj using fun c => hT c (Finset.notMem_empty c)
      have he : v = fun c => axis (j c) := funext hj
      rw [he, expand, Finset.sum_eq_single j]
      · simp [axis]
      · intro k _ hk
        obtain ⟨c, hc⟩ := Function.ne_iff.mp hk
        rw [Finset.prod_eq_zero (Finset.mem_univ c), zero_mul]
        simp [axis, hc]
      · simp
    | insert c T hc ih =>
      intro v hv hT
      have hstep (i : Fin 3) : value K Δ B l (update v c (axis i)) x =
          expand K Δ B l x (update v c (axis i)) := by
        refine ih _ (fun d => ?_) fun d hd => ?_
        · by_cases hdc : d = c
          · subst d
            rw [update_self]
            exact radius_axis i
          · rw [update_of_ne hdc]
            exact hv d
        · by_cases hdc : d = c
          · subst d
            exact ⟨i, update_self ..⟩
          · rw [update_of_ne hdc]
            exact hT d fun hm => (Finset.mem_insert.mp hm).elim hdc hd
      calc
        _ = value K Δ B l (update v c (v c)) x := by rw [update_eq_self]
        _ = ∑ i, v c i * value K Δ B l (update v c (axis i)) x :=
          limitOf_direction hν hS h ht B l [] hv hx c (hv c)
        _ = ∑ i, v c i * expand K Δ B l x (update v c (axis i)) :=
          Finset.sum_congr rfl fun i _ => congrArg (v c i * ·) (hstep i)
        _ = _ := (expand_slot l x v c).symm
  exact hall Finset.univ v hv fun c hc => absurd (Finset.mem_univ c) hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple
end
