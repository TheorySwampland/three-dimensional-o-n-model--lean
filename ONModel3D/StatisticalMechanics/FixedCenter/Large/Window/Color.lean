module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Window.Condition

/-! The exponential moment of the smoothing error for disjoint windows. The two
sublattices are resampled in turn, uniform-phase-diagram/center/smooth.md,
lines 53–78. No relative entropy of the windows is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Window

open MeasureTheory LeeYang LayerBridge.Capacity PhaseDiagram

variable {N : ℕ+} {T : Type} [Fintype T] [DecidableEq T] [AddCommGroup T] {S : Finset T}
  {β : ℝ} {p : Site →+ T} {i j : Fin N} {X : Type*}

namespace Wave

omit [AddCommGroup T]

omit [DecidableEq T] in
theorem Supported.smooth {w : Wave (T × Fin 2)} {W : Finset T} (h : w.Supported W)
    (s : T × Fin 2 → ℝ) : (w.smooth s).Supported W := h

theorem value_fill {w : Wave (T × Fin 2)} {W : Finset T} (h : w.Supported W)
    (hd : Disjoint S W) (ξ : S → Spin N) (η : T → Spin N) :
    w.value (plane i j (fill S ξ η)) = w.value (plane i j η) := by
  refine Finset.sum_congr rfl fun m _ => ?_
  have he : w.angle m (plane i j (fill S ξ η)) = w.angle m (plane i j η) := by
    unfold angle
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x.1 ∈ W
    · have hs : x.1 ∉ S := fun hs => (Finset.disjoint_left.mp hd hs) hx
      rw [plane, plane, fill_notMem ξ η hs]
    · rw [h m x hx, zero_mul, zero_mul]
  rw [he]

theorem smooth_split (w : Wave (T × Fin 2)) (C : Finset T) (r : ℝ) (u : T × Fin 2 → ℝ) :
    ((w.smooth (mask C r)).smooth (mask Cᶜ r)).value u = (w.smooth fun _ => r).value u := by
  refine smooth_smooth w (fun x => ?_) u
  by_cases h : x.1 ∈ C <;> simp [mask, h]

end Wave

/-- Windows which do not meet, with one bounded wave in each. -/
structure Windows (P : Finset X) (W : X → Finset T) (w : X → Wave (T × Fin 2)) (k : ℕ)
    (A : ℝ) : Prop where
  disjoint : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → Disjoint (W x) (W y)
  card_le : ∀ x ∈ P, (W x).card ≤ k
  supported : ∀ x ∈ P, (w x).Supported (W x)
  bound : ∀ x ∈ P, ∀ u, |(w x).value u| ≤ A

theorem siteBound_nonneg {B : ℝ} (hB : 0 ≤ B) : 0 ≤ siteBound N B := by
  have : (0:ℝ) ≤ (N : ℕ) := Nat.cast_nonneg _
  unfold siteBound scoreBound
  positivity

variable {P : Finset X} {W : X → Finset T} {w : X → Wave (T × Fin 2)} {k : ℕ} {A r z : ℝ}
  {C : Finset T}

/-- The smoothing error of all windows over one independent set. -/
theorem exp_color_le (hN : 12 ≤ N.val) (hij : i ≠ j) (hβ : 0 ≤ β) (hC : Independent p C)
    (h : Windows P W w k A) (hA : 0 ≤ A) (hr : 0 ≤ r) (hz : 0 ≤ z) (hzA : z * (2 * A) ≤ 1) :
    mean (action β p) (fun η => Real.exp (z * ∑ x ∈ P, ((w x).value (plane i j η) -
        ((w x).smooth (Wave.mask C r)).value (plane i j η)))) ≤
      Real.exp (P.card * (z * (r^2 * (A * Real.sqrt k * siteBound N (6*β))) +
        (z * (2 * A))^2)) := by
  classical
  let D (x : X) (η : T → Spin N) : ℝ := (w x).value (plane i j η) -
    ((w x).smooth (Wave.mask C r)).value (plane i j η)
  have hD (x) : Continuous (D x) := (continuous_reading _ i j).sub (continuous_reading _ i j)
  have hA' := continuous_action (N := N) β p
  have hK := siteBound_nonneg (N := N) (by positivity : 0 ≤ 6 * β)
  suffices hs : ∀ Q : Finset X, Q ⊆ P → mean (action β p) (fun η =>
      Real.exp (z * ∑ x ∈ Q, D x η)) ≤ Real.exp (Q.card * (z * (r^2 * (A * Real.sqrt k *
        siteBound N (6*β))) + (z * (2 * A))^2)) from hs P subset_rfl
  intro Q
  induction Q using Finset.induction_on with
  | empty =>
    intro _
    simp [mean_const hA']
  | insert x Q hx ih =>
    intro hQ
    have hxP := hQ (Finset.mem_insert_self x Q)
    have hQP : Q ⊆ P := (Finset.subset_insert x Q).trans hQ
    let S := W x ∩ C
    have hS : Independent p S := fun t ht l hl =>
      hC t (Finset.mem_of_mem_inter_right ht) l (Finset.mem_of_mem_inter_right hl)
    have hsum : Continuous fun η : T → Spin N => ∑ y ∈ Q, D y η :=
      continuous_finsetSum _ fun y _ => hD y
    have hΦ : Continuous fun η : T → Spin N => Real.exp (z * ∑ y ∈ Q, D y η) :=
      (continuous_const.mul hsum).rexp
    have hG : Continuous fun η : T → Spin N => Real.exp (z * D x η) :=
      (continuous_const.mul (hD x)).rexp
    have hl (ξ : S → Spin N) (η : T → Spin N) :
        Real.exp (z * ∑ y ∈ Q, D y (fill S ξ η)) = Real.exp (z * ∑ y ∈ Q, D y η) := by
      congr 2
      refine Finset.sum_congr rfl fun y hy => ?_
      have hyx : x ≠ y := fun he => hx (he ▸ hy)
      have hd : Disjoint S (W y) :=
        (h.disjoint x hxP y (hQP hy) hyx).mono_left Finset.inter_subset_left
      have hw := h.supported y (hQP hy)
      simp only [D, Wave.value_fill hw hd, Wave.value_fill (hw.smooth _) hd]
    have hb (η : T → Spin N) : mean (potential fun s : S => field β p η s)
        (fun ξ => Real.exp (z * D x (fill S ξ η))) ≤
          Real.exp (z * (r^2 * (A * Real.sqrt k * siteBound N (6*β))) + (z * (2 * A))^2) := by
      have he (ξ : S → Spin N) : D x (fill S ξ η) = (w x).value (plane i j (fill S ξ η)) -
          ((w x).smooth (Wave.mask S r)).value (plane i j (fill S ξ η)) := by
        have hm (y : T × Fin 2) (hy : y.1 ∈ W x) : Wave.mask C r y = Wave.mask S r y := by
          simp [Wave.mask, S, hy]
        simp only [D, Wave.smooth_eq_of_supported (h.supported x hxP) hm]
      simp only [he]
      refine (condition_exp_le hN hij hβ (w x) (h.bound x hxP) hr hz hzA η).trans ?_
      refine Real.exp_le_exp.mpr (add_le_add_left ?_ _)
      have hc : Real.sqrt S.card ≤ Real.sqrt k := Real.sqrt_le_sqrt (Nat.cast_le.mpr
        ((Finset.card_le_card Finset.inter_subset_left).trans (h.card_le x hxP)))
      gcongr
    have h1 := mean_mul_le hS hΦ hG (fun η => (Real.exp_pos _).le) hl hb
    have he : (fun η : T → Spin N => Real.exp (z * ∑ y ∈ insert x Q, D y η)) =
        fun η => Real.exp (z * ∑ y ∈ Q, D y η) * Real.exp (z * D x η) := by
      funext η
      rw [Finset.sum_insert hx, ← Real.exp_add]
      congr 1
      ring
    rw [he]
    refine h1.trans ((mul_le_mul_of_nonneg_left (ih hQP) (Real.exp_pos _).le).trans_eq ?_)
    rw [← Real.exp_add, Finset.card_insert_of_notMem hx, Nat.cast_succ]
    congr 1
    ring

/-- The mean of the smoothing error over one independent set. -/
theorem abs_mean_color_le (hN : 12 ≤ N.val) (hij : i ≠ j) (hβ : 0 ≤ β) (hC : Independent p C)
    (h : Windows P W w k A) (hA : 0 ≤ A) (hr : 0 ≤ r) {x : X} (hx : x ∈ P) :
    |mean (action β p) (fun η => (w x).value (plane i j η) -
        ((w x).smooth (Wave.mask C r)).value (plane i j η))| ≤
      r^2 * (A * Real.sqrt k * siteBound N (6*β)) := by
  let S := W x ∩ C
  have hS : Independent p S := fun t ht l hl =>
    hC t (Finset.mem_of_mem_inter_right ht) l (Finset.mem_of_mem_inter_right hl)
  have hK := siteBound_nonneg (N := N) (by positivity : 0 ≤ 6 * β)
  have hm (y : T × Fin 2) (hy : y.1 ∈ W x) : Wave.mask C r y = Wave.mask S r y := by
    simp [Wave.mask, S, hy]
  simp only [Wave.smooth_eq_of_supported (h.supported x hx) hm]
  refine abs_mean_le_of_condition hS ((continuous_reading _ i j).sub (continuous_reading _ i j))
    fun η => ?_
  refine (abs_condition_bias_le hN hij hβ (w x) (h.bound x hx) hr η).trans ?_
  have hc : Real.sqrt S.card ≤ Real.sqrt k := Real.sqrt_le_sqrt (Nat.cast_le.mpr
    ((Finset.card_le_card Finset.inter_subset_left).trans (h.card_le x hx)))
  gcongr

/-- The sites of the two sublattices of a bipartite quotient. -/
def Bipartite (p : Site →+ T) (C : Finset T) : Prop := Independent p C ∧ Independent p Cᶜ

omit [DecidableEq T] [AddCommGroup T] in
theorem Windows.smooth (h : Windows P W w k A) (s : T × Fin 2 → ℝ) :
    Windows P W (fun x => (w x).smooth s) k A :=
  ⟨h.disjoint, h.card_le, fun x hx => (h.supported x hx).smooth s,
    fun x hx => Wave.abs_smooth_le (h.bound x hx) s⟩

theorem abs_mean_error_le (hN : 12 ≤ N.val) (hij : i ≠ j) (hβ : 0 ≤ β) (hC : Bipartite p C)
    (h : Windows P W w k A) (hA : 0 ≤ A) (hr : 0 ≤ r) {x : X} (hx : x ∈ P) :
    |mean (action β p) (fun η => (w x).value (plane i j η) -
        ((w x).smooth fun _ => r).value (plane i j η))| ≤
      2 * (r^2 * (A * Real.sqrt k * siteBound N (6*β))) := by
  have h1 := abs_mean_color_le hN hij hβ hC.1 h hA hr hx
  have h2 := abs_mean_color_le hN hij hβ hC.2 (h.smooth (Wave.mask C r)) hA hr hx
  simp only [Wave.smooth_split] at h2
  have h3 := mean_add (action β p) (F := fun η => (w x).value (plane i j η) -
      ((w x).smooth (Wave.mask C r)).value (plane i j η))
    (G := fun η => ((w x).smooth (Wave.mask C r)).value (plane i j η) -
      ((w x).smooth fun _ => r).value (plane i j η))
    ((continuous_reading _ i j).sub (continuous_reading _ i j))
    ((continuous_reading _ i j).sub (continuous_reading _ i j)) (continuous_action β p)
  simp only [sub_add_sub_cancel] at h3
  rw [h3]
  exact (abs_add_le _ _).trans (by linarith only [h1, h2])

/-- The exponential moment of the centered smoothing error of all windows. -/
theorem exp_error_le (hN : 12 ≤ N.val) (hij : i ≠ j) (hβ : 0 ≤ β) (hC : Bipartite p C)
    (h : Windows P W w k A) (hA : 0 ≤ A) (hr : 0 ≤ r) (hz : 0 ≤ z) (hzA : 4 * (z * A) ≤ 1) :
    mean (action β p) (fun η => Real.exp (z * ∑ x ∈ P, ((w x).value (plane i j η) -
        ((w x).smooth fun _ => r).value (plane i j η)))) ≤
      Real.exp (P.card * (2 * z * (r^2 * (A * Real.sqrt k * siteBound N (6*β))) +
        16 * (z * A)^2)) := by
  have h2z : 0 ≤ 2 * z := by positivity
  have h2 : 2 * z * (2 * A) ≤ 1 := by linarith only [hzA]
  have hA' := continuous_action (N := N) β p
  let D₁ (η : T → Spin N) : ℝ := ∑ x ∈ P, ((w x).value (plane i j η) -
    ((w x).smooth (Wave.mask C r)).value (plane i j η))
  let D₂ (η : T → Spin N) : ℝ := ∑ x ∈ P, (((w x).smooth (Wave.mask C r)).value (plane i j η) -
    ((w x).smooth fun _ => r).value (plane i j η))
  have hD₁ : Continuous D₁ := continuous_finsetSum _ fun x _ =>
    (continuous_reading _ i j).sub (continuous_reading _ i j)
  have hD₂ : Continuous D₂ := continuous_finsetSum _ fun x _ =>
    (continuous_reading _ i j).sub (continuous_reading _ i j)
  have e1 := exp_color_le hN hij hβ hC.1 h hA hr h2z h2
  have e2 := exp_color_le hN hij hβ hC.2 (h.smooth (Wave.mask C r)) hA hr h2z h2
  simp only [Wave.smooth_split] at e2
  have c1 : Continuous fun η => Real.exp (2 * z * D₁ η) := (continuous_const.mul hD₁).rexp
  have c2 : Continuous fun η => Real.exp (2 * z * D₂ η) := (continuous_const.mul hD₂).rexp
  have hsum (η : T → Spin N) : ∑ x ∈ P, ((w x).value (plane i j η) -
      ((w x).smooth fun _ => r).value (plane i j η)) = D₁ η + D₂ η := by
    simp only [D₁, D₂, ← Finset.sum_add_distrib, sub_add_sub_cancel]
  simp only [hsum]
  have hle (η : T → Spin N) : Real.exp (z * (D₁ η + D₂ η)) ≤
      1/2 * (Real.exp (2 * z * D₁ η) + Real.exp (2 * z * D₂ η)) := by
    have he1 : Real.exp (2 * z * D₁ η) = Real.exp (z * D₁ η) ^ 2 := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    have he2 : Real.exp (2 * z * D₂ η) = Real.exp (z * D₂ η) ^ 2 := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    rw [he1, he2, mul_add, Real.exp_add]
    linarith only [sq_nonneg (Real.exp (z * D₁ η) - Real.exp (z * D₂ η))]
  have c3 : Continuous fun η => Real.exp (z * (D₁ η + D₂ η)) :=
    (continuous_const.mul (hD₁.add hD₂)).rexp
  have c4 : Continuous fun η => Real.exp (2 * z * D₁ η) + Real.exp (2 * z * D₂ η) := c1.add c2
  refine (mean_mono hA' c3 (continuous_const.mul c4) hle).trans ?_
  have h3 := mean_const_mul (action β p)
    (fun η => Real.exp (2 * z * D₁ η) + Real.exp (2 * z * D₂ η)) (1/2)
  rw [mean_add _ c1 c2 hA'] at h3
  refine h3.trans_le ?_
  have e : P.card * (2 * z * (r^2 * (A * Real.sqrt k * siteBound N (6*β))) +
      (2 * z * (2 * A))^2) = P.card * (2 * z * (r^2 * (A * Real.sqrt k * siteBound N (6*β))) +
        16 * (z * A)^2) := by ring
  rw [e] at e1 e2
  linarith only [e1, e2]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Window
end
