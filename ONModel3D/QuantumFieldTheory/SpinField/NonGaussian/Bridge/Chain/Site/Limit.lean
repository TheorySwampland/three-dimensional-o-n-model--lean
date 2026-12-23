module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site.Tail

/-! At a quiet site every mass of a leg, an arm, a pairing or a tail stays bounded, for all leg windows and all mark windows of the family. Along the ultrafilter all these numbers converge together. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site

open MeasureTheory Filter Signed
open scoped ENNReal Topology
variable {P ι : Type} {U : Ultrafilter ι} {A : ι → Place P} {C : P → ℝ} {D : ℝ}
  {x : ∀ i, (A i).I}

theorem weigh_dom {I : Type} [Fintype I] {a a' F G : I → ℝ} {s t : ℝ} (hs : 0 ≤ s) (ha' : 0 ≤ a')
    (h : a ≤ s • a') (hF : ∀ i, 0 ≤ F i) (hG : ∀ i, F i ≤ t * G i) :
    weigh a F ≤ s * t * weigh a' G := by
  rw [weigh,weigh,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  exact (mul_le_mul (h i) (hG i) (hF i) (mul_nonneg hs (ha' i))).trans_eq (by simp; ring)

/-- The mass of a shape in given windows. -/
def Place.shapeMass (A : Place P) (x : A.I) (a ψ b : A.I → ℝ) : Shape → ℝ
  | .leg => A.legMass x a
  | .arm => A.armMass x ψ b
  | .legs => A.legLeg x a a
  | .cross => A.legArm x a ψ b
  | .arms => A.armArm x ψ b ψ b
  | .far => A.legTail x a ψ ψ b

theorem Place.worth_shape (A : Place P) (x : A.I) {a ψ b : A.I → ℝ} (ha : 0 ≤ a) (hψ : 0 ≤ ψ)
    (hb : 0 ≤ b) (t : Shape) :
    worth A (A.scale x t) (t.kernel A.graph a ψ b x) = A.shapeMass x a ψ b t := by
  have hZ := measurable_Z A.graph
  cases t
  · exact legMass_eq ha
  · exact armMass_eq hψ hb
  · rw [worth,Shape.kernel,act_cat _ _ hZ]; exact legLeg_eq ha ha
  · rw [worth,Shape.kernel,act_cat _ _ hZ]; exact legArm_eq ha hψ hb
  · rw [worth,Shape.kernel,act_cat _ _ hZ]; exact armArm_eq hψ hb hψ hb
  · rw [worth,Shape.kernel,act_cat _ _ hZ]; exact A.legTail_eq x ha hψ hb

/-- The masses in the base windows are bounded. -/
theorem Quiet.base (hx : Quiet A U x) (n : ℕ) (t : Shape) : ∃ B : ℝ, ∀ᶠ i in U,
    (A i).shapeMass (x i) (A i).w ((A i).marks n) (A i).w t ≤ B := by
  obtain ⟨B,hB⟩ := hx.shape_bound t n
  obtain ⟨B',hB'⟩ := Within.worth_bound (c := 1) (j := 0) (fun i => (A i).scale_nonneg (x i) t)
    (fun i => Tight.refl ((A i).frame n t (x i))) hB
  refine ⟨B',hB'.mono fun i hi => ?_⟩
  rw [← (A i).worth_shape (x i) (A i).ordinary ((A i).marks_nonneg n) (A i).ordinary t]
  exact hi.2

/-- A family of nonnegative numbers below a multiple of a base mass has a limit. -/
theorem Quiet.limit (hx : Quiet A U x) (n : ℕ) (t : Shape) {c : ℝ} (hc : 0 ≤ c) {f : ι → ℝ}
    (hf : ∀ i, 0 ≤ f i)
    (h : ∀ i, f i ≤ c * (A i).shapeMass (x i) (A i).w ((A i).marks n) (A i).w t) :
    ∃ y, Tendsto f U (𝓝 y) := by
  obtain ⟨B,hB⟩ := hx.base n t
  exact Separation.bounded_limit U (C := c*B) (hB.mono fun i hi =>
    ⟨hf i,(h i).trans (mul_le_mul_of_nonneg_left hi hc)⟩)

/-- The limiting numbers of a family of leg windows and mark windows at one site. The entry
arms p q k l pairs the arm through the mark k to p with the arm through l to q, and
tail p q k l pairs the leg to p with the path through k and then l to q. -/
structure Numbers (P : Type) where
  leg : P → ℝ
  arm : P → ℕ → ℝ
  pair : P → P → ℝ
  cross : P → ℕ → P → ℝ
  arms : P → P → ℕ → ℕ → ℝ
  tail : P → P → ℕ → ℕ → ℝ

/-- The masses at the sites x converge to the numbers N. -/
structure Attains (A : ι → Place P) (U : Ultrafilter ι) (x : ∀ i, (A i).I) (N : Numbers P) :
    Prop where
  leg : ∀ p, Tendsto (fun i => (A i).legMass (x i) ((A i).leg p)) U (𝓝 (N.leg p))
  arm : ∀ p k, Tendsto (fun i => (A i).armMass (x i) ((A i).mark k) ((A i).leg p)) U
    (𝓝 (N.arm p k))
  pair : ∀ p q, Tendsto (fun i => (A i).legLeg (x i) ((A i).leg p) ((A i).leg q)) U
    (𝓝 (N.pair p q))
  cross : ∀ p k q, Tendsto (fun i => (A i).legArm (x i) ((A i).leg p) ((A i).mark k) ((A i).leg q))
    U (𝓝 (N.cross p k q))
  arms : ∀ p q k l, Tendsto (fun i => (A i).armArm (x i) ((A i).mark k) ((A i).leg p)
    ((A i).mark l) ((A i).leg q)) U (𝓝 (N.arms p q k l))
  tail : ∀ p q k l, Tendsto (fun i => (A i).legTail (x i) ((A i).leg p) ((A i).mark k)
    ((A i).mark l) ((A i).leg q)) U (𝓝 (N.tail p q k l))

theorem Regular.attains (h : Regular A C D U) (hx : Quiet A U x) :
    ∃ N : Numbers P, Attains A U x N := by
  have hC (p : P) : 0 ≤ |C p| := abs_nonneg _
  have ha (i : ι) (p : P) : (A i).leg p ≤ |C p| • (A i).w := (h.leg_le i p).trans fun j =>
    mul_le_mul_of_nonneg_right (le_abs_self _) ((A i).ordinary j)
  have hm (i : ι) {k n : ℕ} (hk : k < n) : (A i).mark k ≤ (1:ℝ) • (A i).marks n := by
    rw [one_smul]
    exact Finset.single_le_sum (fun j _ => (A i).mark_nonneg j) (Finset.mem_range.mpr hk)
  have hw (i : ι) (l : List ((A i).I × (A i).I)) := walk_nonneg (A i).graph l
  have ho (i : ι) := (A i).ordinary
  have hp (i : ι) := (A i).leg_nonneg
  have hq (i : ι) := (A i).mark_nonneg
  have hM (i : ι) := (A i).marks_nonneg
  have hs (i : ι) := (A i).single_nonneg (x i)
  have hd (i : ι) := (A i).double_nonneg (x i)
  have mul {u a b c : ℝ} (hu : 0 ≤ u) (h : a ≤ c * b) : u * a ≤ c * (u * b) :=
    (mul_le_mul_of_nonneg_left h hu).trans_eq (mul_left_comm ..)
  have one (r : ℝ) : r ≤ 1 * r := (one_mul r).ge
  have h₁ (p : P) : ∃ y, Tendsto (fun i => (A i).legMass (x i) ((A i).leg p)) U (𝓝 y) :=
    hx.limit 0 .leg (c := |C p| * 1) (by positivity)
      (fun i => mul_nonneg (hs i) (weigh_nonneg (hp i p) fun _ => hw i _)) fun i =>
        mul (hs i) (weigh_dom (hC p) (ho i) (ha i p) (fun _ => hw i _) fun _ => one _)
  have h₂ (p : P) (k : ℕ) : ∃ y, Tendsto (fun i =>
      (A i).armMass (x i) ((A i).mark k) ((A i).leg p)) U (𝓝 y) :=
    hx.limit (k+1) .arm (c := 1*(|C p| * 1)) (by positivity)
      (fun i => mul_nonneg (hs i) (weigh_nonneg (hq i k) fun _ => weigh_nonneg (hp i p)
        fun _ => hw i _)) fun i => mul (hs i) (weigh_dom zero_le_one (hM i _)
          (hm i k.lt_succ_self) (fun _ => weigh_nonneg (hp i p) fun _ => hw i _) fun _ =>
            weigh_dom (hC p) (ho i) (ha i p) (fun _ => hw i _) fun _ => one _)
  have h₃ (p q : P) : ∃ y, Tendsto (fun i =>
      (A i).legLeg (x i) ((A i).leg p) ((A i).leg q)) U (𝓝 y) :=
    hx.limit 0 .legs (c := |C p| * (|C q| * 1)) (by positivity)
      (fun i => mul_nonneg (hd i) (weigh_nonneg (hp i p) fun _ => weigh_nonneg (hp i q)
        fun _ => hw i _)) fun i => mul (hd i) (weigh_dom (hC p) (ho i) (ha i p)
          (fun _ => weigh_nonneg (hp i q) fun _ => hw i _) fun _ =>
            weigh_dom (hC q) (ho i) (ha i q) (fun _ => hw i _) fun _ => one _)
  have h₄ (p : P) (k : ℕ) (q : P) : ∃ y, Tendsto (fun i =>
      (A i).legArm (x i) ((A i).leg p) ((A i).mark k) ((A i).leg q)) U (𝓝 y) :=
    hx.limit (k+1) .cross (c := |C p| * (1*(|C q| * 1))) (by positivity)
      (fun i => mul_nonneg (hd i) (weigh_nonneg (hp i p) fun _ => weigh_nonneg (hq i k)
        fun _ => weigh_nonneg (hp i q) fun _ => hw i _)) fun i => mul (hd i)
          (weigh_dom (hC p) (ho i) (ha i p) (fun _ => weigh_nonneg (hq i k) fun _ =>
            weigh_nonneg (hp i q) fun _ => hw i _) fun _ => weigh_dom zero_le_one (hM i _)
              (hm i k.lt_succ_self) (fun _ => weigh_nonneg (hp i q) fun _ => hw i _) fun _ =>
                weigh_dom (hC q) (ho i) (ha i q) (fun _ => hw i _) fun _ => one _)
  have h₅ (p q : P) (k l : ℕ) : ∃ y, Tendsto (fun i => (A i).armArm (x i) ((A i).mark k)
      ((A i).leg p) ((A i).mark l) ((A i).leg q)) U (𝓝 y) :=
    hx.limit (max k l+1) .arms (c := 1*(|C p| * (1*(|C q| * 1)))) (by positivity)
      (fun i => mul_nonneg (hd i) (weigh_nonneg (hq i k) fun _ => weigh_nonneg (hp i p) fun _ =>
        weigh_nonneg (hq i l) fun _ => weigh_nonneg (hp i q) fun _ => hw i _)) fun i => mul (hd i)
          (weigh_dom zero_le_one (hM i _) (hm i (Nat.lt_succ_of_le (le_max_left ..)))
            (fun _ => weigh_nonneg (hp i p) fun _ => weigh_nonneg (hq i l) fun _ =>
              weigh_nonneg (hp i q) fun _ => hw i _) fun _ => weigh_dom (hC p) (ho i) (ha i p)
                (fun _ => weigh_nonneg (hq i l) fun _ => weigh_nonneg (hp i q) fun _ => hw i _)
                  fun _ => weigh_dom zero_le_one (hM i _) (hm i (Nat.lt_succ_of_le (le_max_right ..)))
                    (fun _ => weigh_nonneg (hp i q) fun _ => hw i _) fun _ =>
                      weigh_dom (hC q) (ho i) (ha i q) (fun _ => hw i _) fun _ => one _)
  have h₆ (p q : P) (k l : ℕ) : ∃ y, Tendsto (fun i => (A i).legTail (x i) ((A i).leg p)
      ((A i).mark k) ((A i).mark l) ((A i).leg q)) U (𝓝 y) :=
    hx.limit (max k l+1) .far (c := |C p| * (1*(1*(|C q| * 1)))) (by positivity)
      (fun i => mul_nonneg (hd i) (weigh_nonneg (hp i p) fun _ => weigh_nonneg (hq i k) fun _ =>
        weigh_nonneg (hq i l) fun _ => weigh_nonneg (hp i q) fun _ => hw i _)) fun i => mul (hd i)
          (weigh_dom (hC p) (ho i) (ha i p) (fun _ => weigh_nonneg (hq i k) fun _ =>
            weigh_nonneg (hq i l) fun _ => weigh_nonneg (hp i q) fun _ => hw i _) fun _ =>
              weigh_dom zero_le_one (hM i _) (hm i (Nat.lt_succ_of_le (le_max_left ..)))
                (fun _ => weigh_nonneg (hq i l) fun _ => weigh_nonneg (hp i q) fun _ => hw i _)
                  fun _ => weigh_dom zero_le_one (hM i _) (hm i (Nat.lt_succ_of_le (le_max_right ..)))
                    (fun _ => weigh_nonneg (hp i q) fun _ => hw i _) fun _ =>
                      weigh_dom (hC q) (ho i) (ha i q) (fun _ => hw i _) fun _ => one _)
  choose y₁ h₁ using h₁
  choose y₂ h₂ using h₂
  choose y₃ h₃ using h₃
  choose y₄ h₄ using h₄
  choose y₅ h₅ using h₅
  choose y₆ h₆ using h₆
  exact ⟨⟨y₁,y₂,y₃,y₄,y₅,y₆⟩,h₁,h₂,h₃,h₄,h₅,h₆⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site
end
