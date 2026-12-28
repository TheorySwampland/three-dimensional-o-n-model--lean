module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple.Splitting

/-!
# Separating one pair from the others

One additional current at finite width is the difference of two kernels
in which its ends are ordinary spins.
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
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S₀ : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}
    {B r : ℝ} {C S : Type} [Fintype C] [Fintype S] [DecidableEq C]
    {v : C → Point 2} {u : Point 2} {x : Option C ⊕ S → Point 2}

/-- The two ends of the additional pair become the first two spins. -/
def opened (r : ℝ) (u : Point 2) (x : Option C ⊕ S → Point 2) : C ⊕ (Fin 2 ⊕ S) → Point 2 :=
  Sum.elim (fun c => x (Sum.inl (some c)))
    (Sum.elim ![x (Sum.inl none) - r • u, x (Sum.inl none) + r • u] fun s => x (Sum.inr s))

/-- Include the direction or the width of the additional pair. -/
def adjoin {α : Type*} (a : α) (f : C → α) : Option C → α := fun c => c.elim a f

private def ends_equiv (C S : Type) : (C × Bool) ⊕ (Fin 2 ⊕ S) ≃ (Option C × Bool) ⊕ S where
  toFun := Sum.elim (fun p => Sum.inl (some p.1, p.2))
    (Sum.elim (fun k => Sum.inl (none, decide (k = 1))) Sum.inr)
  invFun := Sum.elim (fun p => p.1.elim (Sum.inr (Sum.inl (if p.2 then 1 else 0)))
    fun c => Sum.inl (c, p.2)) fun s => Sum.inr (Sum.inr s)
  left_inv := by
    rintro (⟨c, b⟩ | k | s)
    · rfl
    · fin_cases k <;> simp
    · rfl
  right_inv := by
    rintro (⟨c | c, b⟩ | s)
    · cases b <;> simp
    · rfl
    · rfl

theorem packed_peel (hp : Permutes K) (Δ B : ℝ) (w : C → ℝ) (l : S → Fin 2)
    (hi : Injective (ends (adjoin u v) (adjoin r w) x)) :
    packed K Δ B (adjoin u v) (adjoin r w) l x = strength Δ B r *
      (packed K Δ B v w (Sum.elim ![0, 1] l) (opened r u x) -
        packed K Δ B v w (Sum.elim ![1, 0] l) (opened r u x)) := by
  let g := ends_equiv C S
  have he : ends (adjoin u v) (adjoin r w) x ∘ g = ends v w (opened r u x) := by
    funext k
    rcases k with ⟨c, b⟩ | k | s
    · rfl
    · fin_cases k
      · change x (Sum.inl none) + (sign false * r) • u = x (Sum.inl none) - r • u
        simp [sign, sub_eq_add_neg]
      · change x (Sum.inl none) + (sign true * r) • u = x (Sum.inl none) + r • u
        simp [sign]
    · rfl
  have hw (b : Bool) (s : C → Bool) :
      word K (labels (adjoin b s) l) (ends (adjoin u v) (adjoin r w) x) =
        word K (labels s (Sum.elim (if b then ![0, 1] else ![1, 0]) l)) (ends v w (opened r u x)) := by
    rw [← word_congr hp hi g, he]
    congr 1
    funext k
    rcases k with ⟨c, d⟩ | k | s
    · rfl
    · cases b <;> fin_cases k <;> simp [g, ends_equiv, labels, adjoin, color]
    · rfl
  have hs : (∑ s : Option C → Bool, (∏ c, sign (s c)) *
      word K (labels s l) (ends (adjoin u v) (adjoin r w) x)) =
      (∑ s : C → Bool, (∏ c, sign (s c)) *
        word K (labels s (Sum.elim ![0, 1] l)) (ends v w (opened r u x))) -
      ∑ s : C → Bool, (∏ c, sign (s c)) *
        word K (labels s (Sum.elim ![1, 0] l)) (ends v w (opened r u x)) := by
    rw [← (Equiv.piOptionEquivProd (β := fun _ : Option C => Bool)).symm.sum_comp,
      Fintype.sum_prod_type, Fintype.sum_bool, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    have ha (b : Bool) (s : C → Bool) :
        (Equiv.piOptionEquivProd (β := fun _ : Option C => Bool)).symm (b, s) = adjoin b s := by
      funext c
      cases c <;> rfl
    congr 1
    · refine Finset.sum_congr rfl fun s _ => ?_
      rw [ha, hw, Fintype.prod_option]
      change sign true * (∏ c, sign (s c)) * _ = _
      rw [show sign true = 1 from rfl, one_mul]
      rfl
    · refine Finset.sum_congr rfl fun s _ => ?_
      rw [ha, hw, Fintype.prod_option]
      change sign false * (∏ c, sign (s c)) * _ = _
      rw [show sign false = -1 from rfl, neg_one_mul, neg_mul]
      rfl
  rw [packed, packed, packed, hs, Fintype.prod_option]
  simp only [adjoin, Option.elim_none, Option.elim_some]
  ring

omit [Fintype C] [Fintype S] [DecidableEq C] in
/-- Small ends of the additional pair avoid all other positions. -/
theorem opened_injective {a : ℝ} (hu : radius u = 1) (hr : 0 < r) (hra : r < a)
    (hx : Apart (4*a) x) : Injective (opened r u x) := by
  let f : Unit ⊕ (C ⊕ S) → Option C ⊕ S :=
    Sum.elim (fun _ => Sum.inl none) (Sum.elim (fun c => Sum.inl (some c)) Sum.inr)
  have hf : Injective f := by
    rintro (i | c | s) (j | d | t) h <;> simp_all [f]
  have ha := ends_injective (C := Unit) (S := C ⊕ S) (v := fun _ => u) (w := fun _ => r)
    (x := x ∘ f) (fun _ => hu) (fun _ => ⟨hr, hra⟩)
    (fun i j hij => hx _ _ fun h => hij (hf h)) (hr.trans hra)
  let g : C ⊕ (Fin 2 ⊕ S) → (Unit × Bool) ⊕ (C ⊕ S) :=
    Sum.elim (fun c => Sum.inr (Sum.inl c))
      (Sum.elim (fun k => Sum.inl ((), decide (k = 1))) fun s => Sum.inr (Sum.inr s))
  have hg : Injective g := by
    rintro (c | k | s) (d | m | t) h
    · simp_all [g]
    · simp_all [g]
    · simp_all [g]
    · simp_all [g]
    · fin_cases k <;> fin_cases m <;> simp_all [g]
    · simp_all [g]
    · simp_all [g]
    · simp_all [g]
    · simp_all [g]
  have he : opened r u x = ends (fun _ : Unit => u) (fun _ => r) (x ∘ f) ∘ g := by
    funext k
    rcases k with c | k | s
    · rfl
    · fin_cases k
      · change x (Sum.inl none) - r • u = x (Sum.inl none) + (sign false * r) • u
        simp [sign, sub_eq_add_neg]
      · change x (Sum.inl none) + r • u = x (Sum.inl none) + (sign true * r) • u
        simp [sign]
    · rfl
  rw [he]
  exact ha.comp hg

/-- Uniform splitting of the additional pair for the limiting kernel. -/
theorem value_peel (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀)
    (h : IsConformalScalingLimit ν S₀ z μ M W K Δ) (ht : Current.BoundedTwist) (B : ℝ)
    (l : S → Fin 2) (hu : radius u = 1) (hv : ∀ c, radius (v c) = 1)
    {A : Set (Option C ⊕ S → Point 2)} (hA : IsCompact A) (hi : ∀ x ∈ A, Injective x) :
    TendstoUniformlyOn (fun r x => strength Δ B r *
        (value K Δ B (Sum.elim ![0, 1] l) v (opened r u x) -
          value K Δ B (Sum.elim ![1, 0] l) v (opened r u x)))
      (fun x => value K Δ B l (adjoin u v) x) (𝓝[>] 0) A := by
  have hp := permutes_of_conformal (magneticExtension_conformal hν hS h)
  have hw : ∀ c, radius (adjoin u v c) = 1 := by
    rintro (_ | c)
    · exact hu
    · exact hv c
  obtain ⟨a, _, ha, _, _, hs⟩ := compact_apart hA hi
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  obtain ⟨ρ, hρ, hd⟩ := small_iff.mp (Metric.tendstoUniformlyOn_iff.mp
    (limitOf_uniform hν hS h ht B l [] hA hi) (ε/2) (half_pos hε))
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (lt_min hρ ha))] with r hr hr' x hx
  have hr₀ : 0 < r := hr
  have hxa : Apart (4*a) x := (hs x hx).1.mono (by linarith)
  have hra := hr'.trans_le (min_le_right ρ a)
  have ho := opened_injective (C := C) hu hr₀ hra hxa
  have hlim := ((value_tendsto hν hS h ht B (Sum.elim ![0, 1] l) hv ho).sub
    (value_tendsto hν hS h ht B (Sum.elim ![1, 0] l) hv ho)).const_mul (strength Δ B r)
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  refine le_of_tendsto (tendsto_const_nhds.dist hlim) ?_
  filter_upwards [small_iff.mpr ⟨min ρ a, lt_min hρ ha, fun w hw => hw⟩] with w hww
  have hall : ∀ c, 0 < adjoin r w c ∧ adjoin r w c < min ρ a := by
    rintro (_ | c)
    · exact ⟨hr₀, hr'⟩
    · exact hww c
  have hin := ends_injective hw (fun c => ⟨(hall c).1, (hall c).2.trans_le (min_le_right _ _)⟩)
    hxa ha
  rw [← packed_peel hp Δ B w l hin]
  exact (hd _ (fun c => ⟨(hall c).1, (hall c).2.trans_le (min_le_left _ _)⟩) (x, adjoin u v)
    ⟨hx, hw⟩).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple
end
