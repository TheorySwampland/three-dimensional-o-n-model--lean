module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Zero.Region

/-! The square sums with exceptional positions in their natural rectangular form,
including the normal translations needed for a thin band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal

open Finset MeasureTheory Table.Partition
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
  {R r : ℕ} {A s w C B c u : ℝ} {t p : ℤ} {J : Type} [Fintype J] [DecidableEq J]

/-- A rectangle with all but the exceptional slots restricted to a strip. -/
def strip (w : ℝ) (R : ℕ) (T : Finset J) (a : J) : Finset Site :=
  if a ∈ T then slab 1 1 R else slab 1 w R

def Sparse (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (C B c : ℝ) : Prop :=
  ∀ w : ℝ, 1/R ≤ w → w ≤ 1 → ∀ (J : Type) [Fintype J] [DecidableEq J],
    4 ≤ Fintype.card J → ∀ T : Finset J,
      rect (strip w R T) (baseJet i j ν R) ≤
        (C*Fintype.card J)^(B*Fintype.card J) * w^(c*Fintype.card J - B*T.card)

omit [Fintype J] in
theorem strip_mem {T : Finset J} {x : Site} {a : J} (hw : w ≤ 1) :
    x ∈ strip w R T a ↔ x ∈ slab 1 1 R ∧ (a ∉ T → (x 0:ℝ) ≤ w*R) := by
  rw [strip]
  split_ifs with h
  · simp [h]
  · refine ⟨fun hx => ⟨slab_mono le_rfl hw hx,fun _ => (mem_slab.mp hx).2.2.1⟩,?_⟩
    exact fun ⟨hx,hk⟩ => mem_slab.mpr ⟨(mem_slab.mp hx).1,(mem_slab.mp hx).2.1,hk h,
      (mem_slab.mp hx).2.2.2⟩

theorem sparse (h : Setting β ν i j) :
    ∃ c > (0:ℝ), ∃ B ≥ (1:ℝ), ∃ η₁ > 0, ∀ η : ℝ, 0 < η → η ≤ η₁ →
      ∀ C₀ : ℝ, ∃ C ≥ (1:ℝ), Late i j ν η C₀ fun R => Sparse i j ν R C B c := by
  classical
  obtain ⟨c,hc,B,η₁,hη₁,h'⟩ := Cumulant.Count.cumulant_except h
  refine ⟨c,hc,max B 1,le_max_right _ _,η₁,hη₁,fun η hη hη' C₀ => ?_⟩
  obtain ⟨C,hC,R₀,hR₀⟩ := h' η hη hη' C₀
  refine ⟨C,hC,max R₀ 1,fun R hR hrec w hw hw' J _ _ hJ T => ?_⟩
  let k := Fintype.card J
  let e := Fintype.equivFin J
  let U := T.map e.toEmbedding
  have he : rect (strip w R T) (baseJet i j ν R) =
      rect (strip w R U) (baseJet i j ν R) := by
    have : Nonempty (Fin k) := ⟨⟨0,by unfold k; omega⟩⟩
    refine rect_equiv e.symm ?_ (fun x => (joint_equiv _ _ e.symm x).symm)
    intro a
    obtain ⟨b,rfl⟩ := e.surjective a
    simp [strip,U]
  rw [he]
  have hsub : ∀ a, strip w R U a ⊆ slab 1 1 R :=
    fun _ _ hx => ((strip_mem hw').mp hx).1
  rw [← clip_size hsub]
  have he' (x : Fin k → ↥(slab 1 1 R)) :
      clip (slab 1 1 R) (strip w R U) (baseJet i j ν R) x =
      if ∀ a ∉ U, ((x a).val 0:ℝ) ≤ w * R then zero i j ν R (slab 1 1 R) x else 0 := by
    rw [clip]
    have hiff : (∀ a, (x a).val ∈ strip w R U a) ↔
        ∀ a ∉ U, ((x a).val 0:ℝ) ≤ w * R :=
      forall_congr' fun a => (strip_mem hw').trans (and_iff_right (x a).property)
    simp only [hiff]
    rfl
  rw [funext he']
  have h₁ := hR₀ R ((le_max_left _ _).trans hR) hrec w hw hw' k hJ U
  have hu : #U = #T := card_map _
  rw [hu] at h₁
  have hw₀ : 0 < w := by
    have hr : (0:ℝ) < R := Nat.cast_pos.mpr ((le_max_right _ _).trans hR)
    exact (by positivity : (0:ℝ) < 1/R).trans_le hw
  have hk : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by unfold k; omega)
  have hCk := one_le_mul_of_one_le_of_one_le hC hk
  exact h₁.trans (mul_le_mul
    (Real.rpow_le_rpow_of_exponent_le hCk (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Nat.cast_nonneg _)))
    (Real.rpow_le_rpow_of_exponent_ge hw₀ hw' (sub_le_sub_left
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)) _))
    (by positivity) (by positivity))


/-- The ordinary slots lie in the short interval. Every slot, including an
exceptional one, satisfies the gap restriction. -/
structure Fits (D : Finset Site) (A : ℝ) (R r : ℕ) (p : ℤ) (X : J → Finset Site)
    (T : Finset J) : Prop where
  forward : ∀ a, X a ⊆ ahead D A R r p
  short : ∀ a ∉ T, X a ⊆ core D A R r p

variable {X : J → Finset Site} {T : Finset J}

omit [Fintype J] in
theorem Fits.shift (h : Fits (slab s w R) A R r p X T) (hh : Region s w A R r p)
    {a : J} {x : Site} (hx : x ∈ X a) {d : ℕ} (hd : d < ⌈length A R r⌉₊) :
    slide (1-p+d) x ∈ strip ((r:ℝ)^(3-A)) R T a := by
  rw [strip]
  split_ifs with ha
  · exact hh.shift (h.forward _ hx) hd
  · exact hh.shift_core (h.short _ ha hx) hd

theorem Fits.average (h : Fits (slab s w R) A R r p X T) (hh : Region s w A R r p)
    (hν : IsReflectionPositiveState ν.toMeasure) (a : J) (hu : 0 ≤ u)
    (hi : ∀ x ∈ X a, x 0 ∈ levels t u R) :
    rect X (baseJet i j ν R) ≤ Real.sqrt (u*(r:ℝ)^(A-2)) *
      rect (strip ((r:ℝ)^(3-A)) R T) (baseJet i j ν R) := by
  let g := ⌈length A R r⌉₊
  let φ (d : Fin g) (x : J → Site) := fun b => slide (1-p+d.val) (x b)
  have hinj (d : Fin g) : Function.Injective (φ d) := fun _ _ he =>
    funext fun b => slide_inj _ (congrFun he b)
  have h₁ := average_le (X := Fintype.piFinset X)
    (Y := Fintype.piFinset (strip ((r:ℝ)^(3-A)) R T))
    (f := fun x => baseJet i j ν R x ^ 2) (F := fun x => baseJet i j ν R x ^ 2)
    (1-p) φ hinj (fun x => x a 0) (fun x => x a 0)
    (fun d x => (add_assoc _ _ _).symm)
    (fun _ _ => sq_nonneg _) (fun x hx _ => hi _ (Fintype.mem_piFinset.mp hx a))
    (fun d x hx => ⟨Fintype.mem_piFinset.mpr fun b =>
      h.shift hh (Fintype.mem_piFinset.mp hx b) d.isLt,
      le_of_eq (congrArg (· ^ 2) (joint_shift hν (1-p+d.val) x _).symm)⟩)
  have hg : (0:ℝ) < g := (zero_lt_one.trans_le hh.length_one).trans_le (Nat.le_ceil _)
  have h₂ : (#(levels t u R):ℝ)/g ≤ u*(r:ℝ)^(A-2) := by
    refine (div_le_div_of_nonneg_right (card_levels hu) hg.le).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hh.shift_count hu
  rw [rect,rect,← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt (le_trans ?_ (mul_le_mul_of_nonneg_right h₂
    (sum_nonneg fun _ _ => sq_nonneg _)))
  rw [div_mul_eq_mul_div,le_div_iff₀ hg,mul_comm]
  exact h₁



theorem Fits.le (h : Fits (slab s w R) A R r p X T) (hh : Region s w A R r p)
    (hν : IsReflectionPositiveState ν.toMeasure) :
    rect X (baseJet i j ν R) ≤ rect (strip ((r:ℝ)^(3-A)) R T) (baseJet i j ν R) := by
  refine Real.sqrt_le_sqrt (sum_le_sum_of_injOn (fun x => slide (1-p) ∘ x)
    (Function.Injective.comp_left (slide_inj _)).injOn ?_ ?_ (fun _ _ _ => sq_nonneg _))
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    refine Fintype.mem_piFinset.mpr fun a => ?_
    have hd : 0 < ⌈length A R r⌉₊ :=
      Nat.lt_ceil.mpr (by rw [Nat.cast_zero]; linarith [hh.length_one])
    simpa using h.shift hh (Fintype.mem_piFinset.mp hx a) hd
  · exact fun x _ => le_of_eq (congrArg (· ^ 2) (joint_shift hν (1-p) x _).symm)


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal
end
