module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Endpoint.Upper
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Endpoint.Change
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Result

/-! The limits and the bounds of the words of endpoint.md at a fixed scale `ε` of the residues,
for points in general position: no two of them share a coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {a b m p q x y z : Space} {ε : ℝ} {L : ℕ} {c : List Space}

/-- Points in general position, further apart than the residues, well inside the box. -/
def Posed (L : ℕ) (ε : ℝ) (c : List Space) : Prop :=
  (∀ p ∈ c, 4 * ‖p‖ + 3 * ε < L) ∧ c.Pairwise fun p q => Split p q ∧ 3 * ε < ‖p - q‖

theorem Posed.room (h : Posed L ε c) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r ≤ ε ∧ c.Pairwise (Far r) := by
  have h1 : ∀ᶠ r : ℝ in 𝓝[>] 0, c.Pairwise (Far r) := by
    obtain ⟨-,h2⟩ := h
    induction c with
    | nil => exact .of_forall fun _ => .nil
    | cons p c ih =>
      obtain ⟨h3,h4⟩ := List.pairwise_cons.mp h2
      have h5 : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ q ∈ c, Far r p q :=
        (Filter.eventually_all_finite c.finite_toSet).mpr fun q hq => (h3 q hq).1.far
      exact (h5.and (ih h4)).mono fun r hr => List.pairwise_cons.mpr hr
  obtain ⟨r,h2,h3,h4⟩ := (h1.and (small_pos.and
    ((eventually_le_nhds hε).filter_mono nhdsWithin_le_nhds))).exists
  exact ⟨r,h3,h4,h2⟩

theorem Posed.sublist {d : List Space} (h : Posed L ε c) (hd : d.Sublist c) : Posed L ε d :=
  ⟨fun p hp => h.1 p (hd.subset hp),h.2.sublist hd⟩

/-- The normalized two-point function of the residues. -/
def sway (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (L : ℕ) (ε : ℝ) (R : ℕ)
    (p q : Space) : ℝ := ‖p - q‖ * link i j ν L ε R p q / (4 * coefficient i j ν R ^ 2)

/-- The normalized word of a double label and two residues. -/
def sweep (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (L : ℕ) (ε : ℝ) (R : ℕ)
    (p q q' : Space) : ℝ :=
  ‖p - q‖ * ‖p - q'‖ * fork i j ν L ε R p q q' / (8 * coefficient i j ν R ^ 3)

theorem posed_link (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p q : Space) (ε : ℝ) (L : ℕ), 0 < ε → Posed L ε [p,q] →
      ∀ᶠ R in atTop, |sway i j ν L ε R p q| ≤ C := by
  obtain ⟨C,hC,h1⟩ := link_bound h hij hf (hf.regular h hij) (hf.null h hij) (hf.expansion h hij)
    (hf.positive h hij) (hf.constant h hij) (hf.exclude h hij)
  obtain ⟨A,B,hA,hp⟩ := hf.positive h hij
  refine ⟨(C + 1) / (4 * A ^ 2),by positivity,fun p q ε L hε hF => ?_⟩
  obtain ⟨r,hr,hrε,h2⟩ := hF.room hε
  simp only [Posed,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
    List.pairwise_cons,IsEmpty.forall_iff,implies_true,List.Pairwise.nil,and_true] at hF h2
  obtain ⟨⟨h3,h4⟩,h5,h6⟩ := hF
  have hd : 0 < ‖p - q‖ := by linarith
  have hn := norm_nonneg p
  have hn' := norm_nonneg q
  have h7 := (link_change (hf.null h hij) (ε' := min ε (r / 64)) (by positivity) (min_le_left _ _)
    h6 (by linarith) (by linarith)).const_mul ‖p - q‖
  rw [mul_zero] at h7
  filter_upwards [h1 p q r (min ε (r / 64)) L (by positivity)
    (by linarith [min_le_right ε (r / 64)]) h2 (by linarith),h7.abs.eventually_le_const
      (by rw [abs_zero]; exact one_pos),hp] with R h8 h9 h10
  have hα := hA.trans_le h10.1
  rw [sway,abs_div,abs_of_pos (by positivity : 0 < 4 * coefficient i j ν R ^ 2)]
  refine div_le_div₀ (by positivity) ?_ (by positivity) (by gcongr; exact h10.1)
  have h11 : ‖p - q‖ * |link i j ν L (min ε (r / 64)) R p q| ≤ C := by
    calc _ ≤ ‖p - q‖ * (C * ‖p - q‖⁻¹) := by gcongr
      _ = C := by field_simp
  have h12 := abs_sub_abs_le_abs_sub (‖p - q‖ * link i j ν L ε R p q)
    (‖p - q‖ * link i j ν L (min ε (r / 64)) R p q)
  rw [← mul_sub,abs_mul ‖p - q‖ (link i j ν L (min ε (r / 64)) R p q),abs_norm] at h12
  rw [mul_sub,abs_sub_comm,← mul_sub] at h9
  linarith

theorem posed_fork (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m p q : Space) (ε : ℝ) (L : ℕ), 0 < ε → Posed L ε [m,p,q] →
      ∀ᶠ R in atTop, |sweep i j ν L ε R m p q| ≤ C := by
  obtain ⟨C,hC,h1⟩ := fork_bound h hij hf (hf.regular h hij) (hf.null h hij) (hf.expansion h hij)
    (hf.positive h hij) (hf.constant h hij) (hf.exclude h hij) (hf.star h hij)
  obtain ⟨A,B,hA,hp⟩ := hf.positive h hij
  refine ⟨(C + 1) / (8 * A ^ 3),by positivity,fun m p q ε L hε hF => ?_⟩
  obtain ⟨r,hr,hrε,h2⟩ := hF.room hε
  simp only [Posed,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
    List.pairwise_cons,IsEmpty.forall_iff,implies_true,List.Pairwise.nil,and_true] at hF h2
  obtain ⟨⟨l1,l2,l3⟩,⟨⟨-,h3⟩,-,h4⟩,-,h5⟩ := hF
  obtain ⟨⟨f1,f2⟩,f3⟩ := h2
  have hd : 0 < ‖m - p‖ * ‖m - q‖ := mul_pos (by linarith) (by linarith)
  have hn := norm_nonneg m
  have hn' := norm_nonneg p
  have hn'' := norm_nonneg q
  have h7 := (fork_change (hf.null h hij) (ε' := min ε (r / 64)) (by positivity) (min_le_left _ _)
    h3 h4 h5 (by linarith) (by linarith) (by linarith)).const_mul (‖m - p‖ * ‖m - q‖)
  rw [mul_zero] at h7
  filter_upwards [h1 m p q r (min ε (r / 64)) L (by positivity)
    (by linarith [min_le_right ε (r / 64)]) f1 f2 f3 (by linarith) (by linarith),
      h7.abs.eventually_le_const (by rw [abs_zero]; exact one_pos),hp] with R h8 h9 h10
  have hα := hA.trans_le h10.1
  rw [sweep,abs_div,abs_of_pos (by positivity : 0 < 8 * coefficient i j ν R ^ 3)]
  refine div_le_div₀ (by positivity) ?_ (by positivity) (by gcongr; exact h10.1)
  set d := ‖m - p‖ * ‖m - q‖
  have h11 : d * |fork i j ν L (min ε (r / 64)) R m p q| ≤ C := by
    calc _ ≤ d * (C * (‖m - p‖⁻¹ * ‖m - q‖⁻¹)) := by gcongr
      _ = d * (C * d⁻¹) := by rw [← mul_inv]
      _ = C := by field_simp
  have h12 := abs_sub_abs_le_abs_sub (d * fork i j ν L ε R m p q)
    (d * fork i j ν L (min ε (r / 64)) R m p q)
  rw [← mul_sub,abs_mul d (fork i j ν L (min ε (r / 64)) R m p q),abs_of_pos hd] at h12
  rw [mul_sub,abs_sub_comm,← mul_sub] at h9
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
