module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Shift.Half
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Shift.Cube

/-! The mixed differences of a whole word, plateau/maximum.md (2). Each difference gains the
reciprocal of the distance by which the plane moves to the word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Shift

open MeasureTheory MvPolynomial
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N} {k : Fin 3}
  {up : Bool} {D r : ℕ} {W : Word} {S : Set Site} {c : ℤ}

theorem graded_move (h : Graded S c W) (x : Site) : Graded ((· + x) '' S) c (move x W) := by
  classical
  constructor
  · intro d hd
    obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ _ _ hd
    rw [← h.charge hu, Finsupp.weight_apply, Finsupp.weight_apply,
      Finsupp.sum_mapDomain_index (by simp) fun _ _ _ => add_smul _ _ _]
  · refine mem_supported.mpr fun l hl => ?_
    obtain ⟨l', hl', rfl⟩ := Finset.mem_image.mp (vars_rename _ W hl)
    exact ⟨l'.1, mem_supported.mp h.support (Finset.mem_coe.mpr hl'), rfl⟩

theorem move_add (x y : Site) (W : Word) : move x (move y W) = move (x + y) W := by
  rw [move, move, move, rename_rename]
  congr 2
  funext l
  simp only [Function.comp_apply, add_assoc, add_comm x y]

/-- A word or its difference in one direction. -/
def jump (l : Fin 3) (b : Bool) (W : Word) : Word := if b then move (Pi.single l 1) W - W else W

/-- The mixed difference of a translate. -/
def mixture (a b e : Bool) (y : Site) (W : Word) : Word := move y (jump 2 e (jump 1 b (jump 0 a W)))

theorem jump_graded (h : Graded (box r : Set Site) c W) (l : Fin 3) (b : Bool) :
    Graded (box (r + 1) : Set Site) c (jump l b W) := by
  have h1 : Graded (box (r + 1) : Set Site) c W := h.mono fun y hy => box_mono (Nat.le_succ r) hy
  cases b
  · exact h1
  · refine ((graded_move h (Pi.single l 1)).mono ?_).sub h1
    rintro _ ⟨y, hy, rfl⟩
    refine Finset.mem_coe.mpr (mem_box.mpr fun t => ?_)
    have h2 := mem_box.mp (Finset.mem_coe.mp hy) t
    have h3 : (Pi.single l 1 : Site) t = 0 ∨ (Pi.single l 1 : Site) t = 1 := by
      by_cases h : t = l
      · subst h
        simp
      · simp [h]
    simp only [Pi.add_apply]
    push_cast
    omega

theorem mixture_graded {m : ℕ} (h : Graded (box m : Set Site) c W) (a b e : Bool) {y : Site}
    (hy : y ∈ box r) : Graded (box (m + 3 + r) : Set Site) c (mixture a b e y W) := by
  refine (graded_move (jump_graded (jump_graded (jump_graded h 0 a) 1 b) 2 e) y).mono ?_
  rintro _ ⟨z, hz, rfl⟩
  refine Finset.mem_coe.mpr (mem_box.mpr fun t => ?_)
  have h1 := mem_box.mp (Finset.mem_coe.mp hz) t
  have h2 := mem_box.mp hy t
  simp only [Pi.add_apply]
  push_cast at h1 ⊢
  omega

theorem read_jump (A : Table) (l : Fin 3) (b : Bool) (W : Word) :
    (fun y => read A (move y (jump l b W))) = diff l b fun y => read A (move y W) := by
  cases b
  · rfl
  · funext y
    simp only [jump, diff, ite_true, map_sub, move_add]

theorem read_mixture (A : Table) (a b e : Bool) (y : Site) (W : Word) :
    read A (mixture a b e y W) = diff 2 e (diff 1 b (diff 0 a fun y => read A (move y W))) y := by
  rw [← read_jump, ← read_jump, ← read_jump]
  rfl

/-- The combination of translations of one difference. -/
def notch (l : Fin 3) (b : Bool) : Shifts := if b then tau (Pi.single l 1) - 1 else 1

theorem observe_jump (l : Fin 3) (b : Bool) (W : Word) :
    (fun σ => (observe i j σ (jump l b W)).re) = act (notch l b) (fun σ => (observe i j σ W).re) ∧
      (fun σ => (observe i j σ (jump l b W)).im) =
        act (notch l b) fun σ => (observe i j σ W).im := by
  cases b
  · simp [jump, notch]
  · constructor <;>
    · funext σ
      simp [jump, notch, act_tau, shift_apply, observe_move]

theorem observe_mixture (a b e : Bool) (y : Site) (W : Word) :
    (fun σ => (observe i j σ (mixture a b e y W)).re) =
        act (tau y * (notch 2 e * notch 1 b * notch 0 a)) (fun σ => (observe i j σ W).re) ∧
      (fun σ => (observe i j σ (mixture a b e y W)).im) =
        act (tau y * (notch 2 e * notch 1 b * notch 0 a)) fun σ => (observe i j σ W).im := by
  simp only [act_mul, act_tau, ← (observe_jump _ _ _).1, ← (observe_jump _ _ _).2]
  constructor <;>
  · funext σ
    rw [shift_apply, mixture, observe_move]

/-- The gain of a difference. -/
def gain (P : ℕ) (b : Bool) : ℝ := if b then 144 / P else 1

theorem gain_nonneg (P : ℕ) (b : Bool) : 0 ≤ gain P b := by
  unfold gain
  split_ifs <;> positivity

theorem notch_bound (hr : IsReflectionPositiveState ν.toMeasure) (k l : Fin 3) (up b : Bool) {P : ℕ}
    (hP : 1 ≤ P) : IsBound ν (face k up) (notch l b * tau (face k up).v ^ P) (gain P b) := by
  cases b
  · have h := (tau_bound hr (face k up)).pow zero_le_one P
    simpa [notch, gain] using h
  · obtain ⟨p, rfl⟩ : ∃ p, P = p + 1 := ⟨P - 1, by omega⟩
    have h := face_step hr k l up p
    simpa [notch, gain] using h

/-- The mixed differences of a real observable near the origin. -/
theorem notch_form (hr : IsReflectionPositiveState ν.toMeasure) {F : SpinConfiguration N → ℝ}
    (hF : Above (face k up) (-(2 * (D / 4 : ℕ))) F) {P : ℕ} (hP : 1 ≤ P) (hD : 2 * (r + 3 * P) + 1 ≤ D)
    (a b e : Bool) {y : Site} (hy : y ∈ box r) :
    let G := act (tau y * (notch 2 e * notch 1 b * notch 0 a)) F
    form ν (face k up) (-(2 * D - 1)) G G ≤
      (gain P e * gain P b * gain P a) ^ 2 * form ν (face k up) (-D) F F := by
  intro G
  set n := face k up with hn
  set s := r + 3 * P with hs
  set F₀ := shift (-(s • n.v)) F with hF₀
  have hsv : n.ht (s • n.v) = 2 * s := by
    have h2 : s • (2:ℤ) = s * 2 := nsmul_eq_mul _ _
    rw [map_nsmul, n.ht_v, h2, mul_comm]
  have h0 : Above n (-(2 * D - 1)) F₀ := (hF.shift _).mono (by
    rw [map_neg, hsv]
    omega)
  have he : act (tau n.v ^ s) F₀ = F := by
    rw [hF₀, ← act_tau (-(s • n.v)), ← act_mul, ← tau_nsmul, ← tau_add, add_neg_cancel, tau_zero,
      map_one, one_apply_eq_self]
  have hyn : 0 ≤ n.ht (y + r • n.v) := by
    have h2 : r • (2:ℤ) = r * 2 := nsmul_eq_mul _ _
    have h3 := mem_box.mp hy k
    rw [map_add, map_nsmul, n.ht_v, h2, hn, face_ht]
    cases up <;> simp <;> omega
  have g (l : Fin 3) (b : Bool) := notch_bound hr k l up b hP
  have hb := (IsBound.tau hr hyn).mul (((g 2 e).mul (g 1 b) (gain_nonneg P e)).mul (g 0 a)
    (mul_nonneg (gain_nonneg P e) (gain_nonneg P b))) zero_le_one
  have hG : act (tau (y + r • n.v) * (notch 2 e * tau n.v ^ P * (notch 1 b * tau n.v ^ P) *
      (notch 0 a * tau n.v ^ P))) F₀ = G := by
    have h2 : G = act (tau y * (notch 2 e * notch 1 b * notch 0 a)) (act (tau n.v ^ s) F₀) := by
      rw [he]
    rw [h2, ← act_mul, tau_add, tau_nsmul, hs]
    congr 2
    ring
  have h1 := hb.bound h0
  rw [hG, one_mul] at h1
  have hG' : Above n (-(2 * D - 1)) G := by
    rw [← hG]
    exact hb.above h0
  have hFD : Above n (-D) F := hF.mono (by omega)
  have h2 : size ν n (-(2 * D - 1)) F₀ ≤ size ν n (-D) F := by
    rw [hF₀, size_shift hr hF.continuous, map_neg, hsv]
    exact size_mono hr hFD (by omega)
  have h3 : 0 ≤ gain P e * gain P b * gain P a :=
    mul_nonneg (mul_nonneg (gain_nonneg P e) (gain_nonneg P b)) (gain_nonneg P a)
  rw [← size_sq hr hG', ← size_sq hr hFD, ← mul_pow]
  exact pow_le_pow_left₀ size_nonneg (h1.trans (mul_le_mul_of_nonneg_left h2 h3)) 2

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Shift
end
