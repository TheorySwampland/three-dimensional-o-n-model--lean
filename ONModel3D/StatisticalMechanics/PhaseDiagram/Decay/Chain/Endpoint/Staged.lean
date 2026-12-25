module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Endpoint.Expect
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Endpoint.Lattice

/-! The stage of the averages: a stair of marks, the far end and the scale of the residues.
Any choice of distinct points is in general position. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {q₀ b : Space} {κ δ ε : ℝ} {L n : ℕ} {k l m : Fin n} {q : Fin n → Space}

/-- The stage of the averages. -/
structure Staged (q₀ b : Space) (κ δ ε : ℝ) (L n : ℕ) : Prop where
  steps : Steps q₀ b κ δ
  pos : 0 < ε
  fine : 8 * ε ≤ rung κ δ n
  box : 4 * ‖b‖ + 3 * ε < L

/-- The origin, the far end and the marks. -/
def pinned (b : Space) (q : Fin n → Space) : Fin (n + 2) → Space := Fin.cons 0 (Fin.cons b q)

@[simp] theorem pinned_zero (b : Space) (q : Fin n → Space) : pinned b q 0 = 0 := rfl

@[simp] theorem pinned_one (b : Space) (q : Fin n → Space) : pinned b q 1 = b := rfl

@[simp] theorem pinned_mark (b : Space) (q : Fin n → Space) (k : Fin n) :
    pinned b q k.succ.succ = q k := rfl

theorem pinned_list (b : Space) (q : Fin n → Space) :
    List.ofFn (pinned b q) = 0 :: b :: List.ofFn q := by
  rw [List.ofFn_succ,List.ofFn_succ]
  rfl

theorem Staged.posed (h : Staged q₀ b κ δ ε L n) (hq : Stepped q₀ b κ δ q)
    {c : List (Fin (n + 2))} (hc : c.Nodup) : Posed L ε (c.map (pinned b q)) := by
  have h1 := hq.posed h.steps h.pos h.fine h.box
  rw [← pinned_list] at h1
  have h2 := List.pairwise_ofFn.mp h1.2
  refine ⟨fun p hp => ?_,List.pairwise_map.mpr (hc.imp fun {x y} hxy => ?_)⟩
  · obtain ⟨x,-,rfl⟩ := List.mem_map.mp hp
    exact h1.1 _ (List.mem_ofFn.mpr ⟨x,rfl⟩)
  · rcases lt_or_gt_of_ne hxy with h3 | h3
    · exact h2 h3
    · exact ⟨(h2 h3).1.symm,by rw [norm_sub_rev]; exact (h2 h3).2⟩

theorem Staged.wide (h : Staged q₀ b κ δ ε L n) (hq : Stepped q₀ b κ δ q)
    {c : List (Fin (n + 2))} (hc : c.Nodup) : Wide L ε (c.map (pinned b q)) := by
  have h1 := hq.wide h.steps h.pos h.fine h.box
  rw [← pinned_list] at h1
  have h2 := List.pairwise_ofFn.mp h1.2
  refine ⟨fun p hp => ?_,List.pairwise_map.mpr (hc.imp fun {x y} hxy => ?_)⟩
  · obtain ⟨x,-,rfl⟩ := List.mem_map.mp hp
    exact h1.1 _ (List.mem_ofFn.mpr ⟨x,rfl⟩)
  · rcases lt_or_gt_of_ne hxy with h3 | h3
    · exact h2 h3
    · rw [norm_sub_rev]
      exact h2 h3

theorem two_nodup (h : k ≠ l) : [k.succ.succ,l.succ.succ].Nodup := by simp [h]

theorem origin_nodup (l : Fin n) : [0,l.succ.succ].Nodup := by simp [(Fin.succ_ne_zero _).symm]

theorem origin_two_nodup (h : k ≠ l) : [0,k.succ.succ,l.succ.succ].Nodup := by
  simp [h,(Fin.succ_ne_zero _).symm]

theorem three_nodup (h1 : k ≠ l) (h2 : k ≠ m) (h3 : l ≠ m) :
    [k.succ.succ,l.succ.succ,m.succ.succ].Nodup := by simp [h1,h2,h3]

theorem ends_nodup (h : k ≠ l) : [0,1,k.succ.succ,l.succ.succ].Nodup := by
  have h1 (k : Fin n) : (1 : Fin (n + 2)) ≠ k.succ.succ := fun h => by
    have := congrArg Fin.val h
    simp at this
  simp [h,(Fin.succ_ne_zero _).symm,h1]

theorem ends_three_nodup (h1 : k ≠ l) (h2 : k ≠ m) (h3 : l ≠ m) :
    [0,1,k.succ.succ,l.succ.succ,m.succ.succ].Nodup := by
  have h4 (k : Fin n) : (1 : Fin (n + 2)) ≠ k.succ.succ := fun h => by
    have := congrArg Fin.val h
    simp at this
  simp [h1,h2,h3,(Fin.succ_ne_zero _).symm,h4]

theorem measurable_node (R : ℕ) : Measurable (node R) :=
  (measurable_of_countable (Tensor.point R)).comp (Tensor.measurable_corner R)

theorem expect_pair (h : k ≠ l) {f : Space × Space → ℝ} (hf : Measurable f) :
    ∫ q, f (q k,q l) ∂stair q₀ κ δ n = ∫ w, f w ∂(shellLaw q₀ κ δ k).prod (shellLaw q₀ κ δ l) := by
  rw [← map_two (μ := fun k : Fin n => shellLaw q₀ κ δ k) h,integral_map (by fun_prop)
    hf.aestronglyMeasurable]
  rfl

theorem expect_triple (h1 : k ≠ l) (h2 : k ≠ m) (h3 : l ≠ m) {f : Space × Space × Space → ℝ}
    (hf : Measurable f) : ∫ q, f (q k,q l,q m) ∂stair q₀ κ δ n =
      ∫ w, f w ∂(shellLaw q₀ κ δ k).prod ((shellLaw q₀ κ δ l).prod (shellLaw q₀ κ δ m)) := by
  rw [← map_three (μ := fun k : Fin n => shellLaw q₀ κ δ k) h1 h2 h3,integral_map (by fun_prop)
    hf.aestronglyMeasurable]
  rfl

theorem expect_one (k : Fin n) {f : Space → ℝ} (hf : Measurable f) :
    ∫ q, f (q k) ∂stair q₀ κ δ n = ∫ w, f w ∂shellLaw q₀ κ δ k := by
  rw [← map_one (μ := fun k : Fin n => shellLaw q₀ κ δ k) k,integral_map
    (measurable_pi_apply k).aemeasurable
    hf.aestronglyMeasurable]
  rfl

theorem shell_high (h : Steps q₀ b κ δ) (hk : (k : ℕ) ≠ 0) :
    ∀ᵐ y ∂shellLaw q₀ κ δ k, ‖y‖ ≤ 2 * rung κ δ k := by
  have h1 := dust_shell (if (k : ℕ) = 0 then q₀ else 0) (h.rung_pos k)
  simp only [hk,ite_false,sub_zero] at h1
  unfold shellLaw
  simp only [hk,ite_false]
  exact h1.mono fun y hy => hy.2

theorem node_norm {R : ℕ} (hR : 1 ≤ R) (p : Space) : ‖node R p‖ ≤ ‖p‖ + 2 / R := by
  have h1 := node_near hR p
  rw [norm_sub_rev] at h1
  linarith [norm_le_norm_add_norm_sub' (node R p) p]

theorem measurable_sway (L : ℕ) (ε : ℝ) (R : ℕ) {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → Space}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun w => sway i j ν L ε R (f w) (g w) :=
  ((hf.sub hg).norm.mul (measurable_link L ε R hf hg)).div_const _

theorem measurable_sweep (L : ℕ) (ε : ℝ) (R : ℕ) {Ω : Type*} [MeasurableSpace Ω] {f g k : Ω → Space}
    (hk : Measurable k) (hf : Measurable f) (hg : Measurable g) :
    Measurable fun w => sweep i j ν L ε R (k w) (f w) (g w) :=
  (((hk.sub hf).norm.mul (hk.sub hg).norm).mul (measurable_fork L ε R hk hf hg)).div_const _


/-- A clipped limit. -/
theorem clip_limit {C : ℝ} {s t : ℕ → ℝ} (h : Tendsto (fun R => s R - t R) atTop (𝓝 0))
    (hs : ∀ᶠ R in atTop, |s R| ≤ C) : Tendsto (fun R => s R - clip C (t R)) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_norm_zero.comp h)
  filter_upwards [hs] with R hR
  have h1 := clip_sub C (s R) (t R)
  rwa [clip_eq hR] at h1

theorem eventually_shift (C t : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ R : ℕ in atTop, 1 ≤ R ∧ C * (2 / R / t) ≤ η := by
  have h1 : Tendsto (fun R : ℕ => C * (2 / (R:ℝ) / t)) atTop (𝓝 0) := by
    have := ((tendsto_const_div_atTop_nhds_zero_nat (2:ℝ)).div_const t).const_mul C
    simpa using this
  exact (eventually_ge_atTop 1).and (h1.eventually_le_const hη)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
