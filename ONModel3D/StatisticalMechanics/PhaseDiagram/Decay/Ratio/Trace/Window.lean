module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Input

/-! The charges of the words of arrival/hilbert.md, the windows of height
`D ^ (-5 / 2)`, and the average of the translated sources. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace

open MvPolynomial Finset
open Duration (Window)

variable {S S' : Set Site} {c c' : ℤ} {W W' : Word} {w : Window}

theorem Graded.mono (h : Graded S c W) (hS : S ⊆ S') : Graded S' c W :=
  ⟨h.charge, supported_mono
    (show {l : Site × Bool | l.1 ∈ S} ⊆ {l | l.1 ∈ S'} from fun _ hl => hS hl) h.support⟩

theorem Graded.mul (h : Graded S c W) (h' : Graded S c' W') : Graded S (c + c') (W * W') :=
  ⟨h.charge.mul h'.charge, mul_mem h.support h'.support⟩

theorem Graded.sum {ι : Type*} (s : Finset ι) {F : ι → Word} (h : ∀ x ∈ s, Graded S c (F x)) :
    Graded S c (∑ x ∈ s, F x) :=
  ⟨(weightedHomogeneousSubmodule ℝ _ c).sum_mem fun x hx => (h x hx).charge,
    sum_mem fun x hx => (h x hx).support⟩

theorem Graded.sub (h : Graded S c W) (h' : Graded S c W') : Graded S c (W - W') :=
  ⟨(weightedHomogeneousSubmodule ℝ _ c).sub_mem h.charge h'.charge, sub_mem h.support h'.support⟩

theorem Graded.const (S : Set Site) (r : ℝ) : Graded S 0 (C r) :=
  ⟨isWeightedHomogeneous_C _ r, Subalgebra.algebraMap_mem _ r⟩

theorem Graded.scale (h : Graded S c W) (r : ℝ) : Graded S c (C r * W) := by
  simpa using (Graded.const S r).mul h

theorem graded_letter {x : Site} (hx : x ∈ S) (s : Bool) :
    Graded S (if s then -1 else 1) (X (x, s)) :=
  ⟨isWeightedHomogeneous_X ℝ (fun l : Site × Bool => if l.2 then (-1 : ℤ) else 1) (x, s),
    X_mem_supported.mpr hx⟩

theorem graded_leg (h : ↑w.support ⊆ S) : Graded S 1 (leg w) :=
  Graded.sum _ fun _ hx => (graded_letter (h hx) false).scale _

theorem graded_anti (h : ↑w.support ⊆ S) : Graded S (-1) (anti w) :=
  Graded.sum _ fun _ hx => (graded_letter (h hx) true).scale _

variable {p e f q : Window} {v : ℝ} {d : ℕ → Window} {u : ℕ → ℝ} {Q : ℕ → ℕ → ℝ} {t t' : ℕ}

theorem graded_centred (hp : ↑p.support ⊆ S) (he : ↑e.support ⊆ S) :
    Graded S 1 (centred p e v) := by
  have h := (((Graded.const S (1/2)).mul ((graded_leg hp).mul (graded_leg hp))).mul (graded_anti he))
  rw [← sq] at h
  exact Graded.sub (by simpa using h) ((graded_leg hp).scale v)

theorem graded_single (hp : ↑p.support ⊆ S) (hd : ↑(d t).support ⊆ S) :
    Graded S 0 (single p d u t) := by
  exact Graded.sub (by simpa using (graded_leg hp).mul (graded_anti hd)) (Graded.const S _)

theorem graded_double (hp : ↑p.support ⊆ S) (hd : ↑(d t).support ⊆ S) (hd' : ↑(d t').support ⊆ S) :
    Graded S 0 (double p d u Q t t') := by
  have h := (((Graded.const S (1/2)).mul ((graded_leg hp).mul (graded_leg hp))).mul
    (graded_anti hd)).mul (graded_anti hd')
  rw [← sq] at h
  exact Graded.sub (by simpa using h) (Graded.const S _)

theorem graded_mixed (hp : ↑p.support ⊆ S) (hd : ↑(d t).support ⊆ S) (hd' : ↑(d t').support ⊆ S) :
    Graded S 0 (mixed p d u Q t t') :=
  ((graded_double hp hd hd').sub ((graded_single hp hd').scale _)).sub ((graded_single hp hd).scale _)

theorem graded_product (h : Graded S 0 W) (hq : ↑q.support ⊆ S) : Graded S 1 (W * leg q) := by
  simpa using h.mul (graded_leg hq)

variable (x : Site)

theorem move_centred : move x (centred p e v) = centred (slide x p) (slide x e) v := by
  simp only [centred, map_sub, map_mul, map_pow, move_C, move_leg, move_anti]

theorem move_single : move x (single p d u t * leg q) =
    single (slide x p) (fun l => slide x (d l)) u t * leg (slide x q) := by
  simp only [single, map_sub, map_mul, move_C, move_leg, move_anti]

theorem move_mixed : move x (mixed p d u Q t t' * leg q) =
    mixed (slide x p) (fun l => slide x (d l)) u Q t t' * leg (slide x q) := by
  simp only [mixed, double, single, map_sub, map_mul, map_pow, move_C, move_leg, move_anti]

theorem slide_apply (w : Window) (y : Site) : slide x w y = w (y - x) := by
  have h := Finsupp.mapDomain_apply_of_injective (add_left_injective x) w (y - x)
  simpa [slide] using h

theorem slide_nonneg (hw : 0 ≤ w) : 0 ≤ slide x w := fun y => by
  rw [slide_apply]
  exact show (0:ℝ) ≤ w (y - x) from hw (y - x)

theorem slide_ne (hw : w ≠ 0) : slide x w ≠ 0 := fun h => hw (by
  ext y
  have := DFunLike.congr_fun h (y + x)
  rwa [slide_apply, add_sub_cancel_right] at this)

theorem mem_box {r : ℕ} {y : Site} : y ∈ box r ↔ ∀ k, -(r:ℤ) ≤ y k ∧ y k ≤ r := by
  simp only [box, Fintype.mem_piFinset, mem_Icc]

variable {x}

theorem slide_support {r s : ℕ} (hw : w.support ⊆ box r) (hx : x ∈ box s) :
    (slide x w).support ⊆ box (r + s) := by
  intro y hy
  rw [Finsupp.mem_support_iff, slide_apply] at hy
  have h1 := mem_box.mp (hw (Finsupp.mem_support_iff.mpr hy))
  have h2 := mem_box.mp hx
  refine mem_box.mpr fun k => ?_
  have h3 := h1 k
  have h4 := h2 k
  simp only [Pi.sub_apply] at h3
  push_cast
  omega

/-- The window of constant height `D ^ (-5 / 2)` on a box. -/
def flat (D r : ℕ) : Window := ∑ x ∈ box r, Finsupp.single x (√(D : ℝ) ^ 5)⁻¹

theorem flat_apply (D r : ℕ) (y : Site) :
    flat D r y = if y ∈ box r then (√(D : ℝ) ^ 5)⁻¹ else 0 := by
  classical
  simp [flat, Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem flat_nonneg (D r : ℕ) : 0 ≤ flat D r := fun y => by
  rw [flat_apply]
  split_ifs
  · positivity
  · exact le_rfl

theorem flat_support (D r : ℕ) : (flat D r).support ⊆ box r := by
  intro y hy
  rw [Finsupp.mem_support_iff, flat_apply] at hy
  by_contra h
  exact hy (ite_eq_right h)

theorem flat_ne {D : ℕ} (hD : 1 ≤ D) (r : ℕ) : flat D r ≠ 0 := fun h => by
  have h1 := DFunLike.congr_fun h (0 : Site)
  rw [flat_apply, ite_eq_left (mem_box.mpr fun k => by simp)] at h1
  have : (0:ℝ) < √(D:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hD)
  exact (inv_pos.mpr (pow_pos this 5)).ne' h1

theorem flat_le_slide {D r s : ℕ} (hx : x ∈ box s) : flat D r ≤ slide x (flat D (r + s)) := by
  intro y
  rw [slide_apply, flat_apply, flat_apply]
  split_ifs with h h'
  · exact le_rfl
  · refine absurd (mem_box.mpr fun k => ?_) h'
    have h1 := mem_box.mp h k
    have h2 := mem_box.mp hx k
    simp only [Pi.sub_apply]
    push_cast
    omega
  · positivity
  · exact le_rfl

/-- The average of the translated sources lies below the constant window. -/
theorem average_le {μ : Window} {r b D : ℕ} {C : ℝ} (hC : 0 ≤ C) (hD : 1 ≤ D) (hp : IsSource p b)
    (hμ : IsSource μ r) (hh : ∀ x, μ x ≤ C / (D : ℝ) ^ 3) (hb : b ≤ r) :
    ∑ x ∈ μ.support, μ x • slide x (√(D : ℝ) • p) ≤ C • flat D (2 * r) := by
  classical
  have hs : 0 < √(D:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hD)
  have hs2 : √(D:ℝ) ^ 2 = D := Real.sq_sqrt (Nat.cast_nonneg D)
  intro y
  have he : (∑ x ∈ μ.support, μ x • slide x (√(D : ℝ) • p)) y =
      ∑ x ∈ μ.support, μ x * (√(D:ℝ) * p (y - x)) := by
    simp [Finsupp.finsetSum_apply, slide_apply]
  rw [he, Finsupp.smul_apply, flat_apply, smul_eq_mul]
  have h0 (x : Site) : 0 ≤ p (y - x) := hp.nonneg _
  split_ifs with hy
  · have h1 : ∑ x ∈ μ.support, p (y - x) ≤ 1 := by
      rw [← hp.total, Finsupp.sum]
      have hi : Set.InjOn (fun x => y - x) (μ.support : Set Site) :=
        fun a _ b _ h => sub_right_injective h
      rw [← sum_image (f := fun z => p z) hi]
      rw [sum_subset subset_union_right (s₁ := p.support)
        (s₂ := μ.support.image (fun x => y - x) ∪ p.support)
        fun z _ hz => Finsupp.notMem_support_iff.mp hz]
      exact sum_le_sum_of_subset_of_nonneg subset_union_left fun z _ _ => hp.nonneg z
    calc ∑ x ∈ μ.support, μ x * (√(D:ℝ) * p (y - x))
        ≤ ∑ x ∈ μ.support, C / (D:ℝ) ^ 3 * (√(D:ℝ) * p (y - x)) :=
          sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hh x) (mul_nonneg hs.le (h0 x))
      _ = C / (D:ℝ) ^ 3 * √(D:ℝ) * ∑ x ∈ μ.support, p (y - x) := by
          rw [mul_sum]
          exact sum_congr rfl fun x _ => by ring
      _ ≤ C / (D:ℝ) ^ 3 * √(D:ℝ) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = C * (√(D:ℝ) ^ 5)⁻¹ := by
          have h3 : (D:ℝ) ^ 3 = √(D:ℝ) ^ 6 := by
            calc (D:ℝ) ^ 3 = (√(D:ℝ) ^ 2) ^ 3 := by rw [hs2]
              _ = √(D:ℝ) ^ 6 := by ring
          rw [h3]
          field_simp
  · rw [mul_zero]
    refine (sum_eq_zero fun x hx => ?_).le
    rw [show p (y - x) = 0 from ?_, mul_zero, mul_zero]
    by_contra h
    refine hy (mem_box.mpr fun k => ?_)
    have h1 := mem_box.mp (hp.support (Finsupp.mem_support_iff.mpr h)) k
    have h2 := mem_box.mp (hμ.support hx) k
    simp only [Pi.sub_apply] at h1
    push_cast
    omega

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace
end
