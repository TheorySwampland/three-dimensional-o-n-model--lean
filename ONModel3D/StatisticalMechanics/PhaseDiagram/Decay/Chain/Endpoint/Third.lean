module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Endpoint.Pointwise

/-! The third moment of the marks for points at different scales: the mark of the middle scale
is in the middle of the chain, all other terms are small. Two marks at one scale cost only the
inverse square of their distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {b m u v w x y z : Space} {ε δ s : ℝ} {L R : ℕ}

theorem doubles_swap (p q : Site) : ({p,p,q,q} : Multiset Site) = {q,q,p,p} := by
  ext t
  simp only [Multiset.insert_eq_cons,Multiset.count_cons,Multiset.count_singleton]
  ring

theorem cost_swap (R : ℕ) (a b x y z : Space) : cost i j ν R a b x y z = cost i j ν R a b y x z := by
  rw [cost,cost,third,third,doubles_swap (Tensor.corner R x) (Tensor.corner R y)]
  ring

theorem cost_turn (R : ℕ) (a b x y z : Space) : cost i j ν R a b x y z = cost i j ν R a b x z y := by
  rw [cost,cost,third,third,doubles_swap (Tensor.corner R y) (Tensor.corner R z)]
  ring

/-- The weight of a disconnected term. -/
def loose (p q : Space) : ℝ := ‖p‖ * ‖q‖ * (‖p - q‖⁻¹) ^ 2

/-- The weight of a chain with `m` in the middle. -/
def bent (m p q : Space) : ℝ := ‖m‖ * (‖p‖ + ‖q‖) * (‖m - p‖⁻¹ * ‖m - q‖⁻¹)

theorem loose_nonneg (p q : Space) : 0 ≤ loose p q := by unfold loose; positivity

theorem bent_nonneg (m p q : Space) : 0 ≤ bent m p q := by unfold bent; positivity

theorem order_weight (hy : 0 < ‖y‖) (hz : 0 < ‖z‖) (R : ℕ) :
    ‖m‖ * ‖y‖ * ‖z‖ * ‖b‖ * order i j ν L ε R 0 b m y z = 2 * coefficient i j ν R *
      (‖z‖ * ‖m‖ * (‖b‖ * ‖b - y‖⁻¹) * bare i j ν R z m +
        ‖y‖ * ‖m‖ * (‖b‖ * ‖b - z‖⁻¹) * bare i j ν R y m) +
      (‖m‖ * ‖z‖ * (‖b‖ * ‖b - z‖⁻¹) + ‖m‖ * ‖y‖ * (‖b‖ * ‖b - y‖⁻¹)) * fork i j ν L ε R m y z := by
  rw [order,zero_sub,zero_sub,norm_neg,norm_neg]
  field_simp

/-- The bounds of the words at one configuration. -/
structure Tamed (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (L : ℕ) (ε : ℝ) (R : ℕ)
    (C : ℝ) (m y z : Space) : Prop where
  pos : 0 < coefficient i j ν R
  le : coefficient i j ν R ≤ C
  left : 0 ≤ bare i j ν R z m ∧ bare i j ν R z m ≤ C * (‖z - m‖⁻¹) ^ 2
  right : 0 ≤ bare i j ν R y m ∧ bare i j ν R y m ≤ C * (‖y - m‖⁻¹) ^ 2
  chain : |fork i j ν L ε R m y z| ≤ C * (‖m - y‖⁻¹ * ‖m - z‖⁻¹)

theorem exists_tamed (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (m y z : Space) (ε : ℝ) (L : ℕ), 0 < ε → Posed L ε [m,y,z] →
      ∀ᶠ R in atTop, Tamed i j ν L ε R C m y z := by
  obtain ⟨C₁,hC₁,h1⟩ := posed_bare h hij hf
  obtain ⟨C₂,hC₂,h2⟩ := posed_fork h hij hf
  obtain ⟨A,B,hA,hp⟩ := hf.positive h hij
  have hB : 0 < B := by
    obtain ⟨R,h3,h4⟩ := hp.exists
    linarith
  refine ⟨max 1 (max B (max C₁ (8 * B ^ 3 * C₂))),le_max_left _ _,fun m y z ε L hε hF => ?_⟩
  have h3 := h2 m y z ε L hε hF
  simp only [Posed,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
    List.pairwise_cons,IsEmpty.forall_iff,implies_true,List.Pairwise.nil,and_true] at hF
  obtain ⟨-,⟨⟨-,d1⟩,-,d2⟩,-,-⟩ := hF
  have e1 : 0 < ‖m - y‖ := by linarith
  have e2 : 0 < ‖m - z‖ := by linarith
  have n1 : y ≠ m := fun h => by rw [h,sub_self,norm_zero] at e1; exact lt_irrefl _ e1
  have n2 : z ≠ m := fun h => by rw [h,sub_self,norm_zero] at e2; exact lt_irrefl _ e2
  filter_upwards [h1 z m n2,h1 y m n1,h3,hp] with R h4 h5 h6 h7
  have hα := hA.trans_le h7.1
  have hC : C₁ ≤ max 1 (max B (max C₁ (8 * B ^ 3 * C₂))) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨hα,h7.2.trans ((le_max_left _ _).trans (le_max_right _ _)),⟨h4.1,h4.2.trans (by gcongr)⟩,
    ⟨h5.1,h5.2.trans (by gcongr)⟩,?_⟩
  rw [sweep,abs_div,abs_of_pos (by positivity : 0 < 8 * coefficient i j ν R ^ 3),
    div_le_iff₀ (by positivity),abs_mul,abs_of_pos (mul_pos e1 e2)] at h6
  have h8 : ‖m - y‖ * ‖m - z‖ * |fork i j ν L ε R m y z| ≤ 8 * B ^ 3 * C₂ := by
    refine h6.trans ?_
    calc C₂ * (8 * coefficient i j ν R ^ 3) ≤ C₂ * (8 * B ^ 3) := by gcongr; exact h7.2
      _ = _ := by ring
  rw [← mul_inv,← div_eq_mul_inv,le_div_iff₀ (mul_pos e1 e2),mul_comm]
  exact h8.trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

theorem Tamed.order_le {C : ℝ} (h : Tamed i j ν L ε R C m y z) (hC : 1 ≤ C) (hy : 0 < ‖y‖)
    (hz : 0 < ‖z‖) (hy' : ‖b‖ * ‖b - y‖⁻¹ ≤ 2) (hz' : ‖b‖ * ‖b - z‖⁻¹ ≤ 2) :
    ‖m‖ * ‖y‖ * ‖z‖ * ‖b‖ * order i j ν L ε R 0 b m y z ≤
      4 * C ^ 2 * (loose z m + loose y m + bent m y z) := by
  rw [order_weight hy hz]
  obtain ⟨h1,h2,⟨h3,h4⟩,⟨h5,h6⟩,h7⟩ := h
  have e1 : ‖z‖ * ‖m‖ * (‖b‖ * ‖b - y‖⁻¹) * bare i j ν R z m ≤ 2 * C * loose z m := by
    calc _ ≤ ‖z‖ * ‖m‖ * 2 * (C * (‖z - m‖⁻¹) ^ 2) := by gcongr
      _ = _ := by rw [loose]; ring
  have e2 : ‖y‖ * ‖m‖ * (‖b‖ * ‖b - z‖⁻¹) * bare i j ν R y m ≤ 2 * C * loose y m := by
    calc _ ≤ ‖y‖ * ‖m‖ * 2 * (C * (‖y - m‖⁻¹) ^ 2) := by gcongr
      _ = _ := by rw [loose]; ring
  have e3 : (‖m‖ * ‖z‖ * (‖b‖ * ‖b - z‖⁻¹) + ‖m‖ * ‖y‖ * (‖b‖ * ‖b - y‖⁻¹)) * fork i j ν L ε R m y z ≤
      2 * C * bent m y z := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_of_nonneg (by positivity)]
    calc _ ≤ (‖m‖ * ‖z‖ * 2 + ‖m‖ * ‖y‖ * 2) * (C * (‖m - y‖⁻¹ * ‖m - z‖⁻¹)) := by gcongr
      _ = _ := by rw [bent]; ring
  have f1 := loose_nonneg z m
  have f2 := loose_nonneg y m
  have f3 := bent_nonneg m y z
  have hC0 : 0 < C := by linarith
  calc _ ≤ 2 * C * (2 * C * loose z m + 2 * C * loose y m) + 2 * C * bent m y z := by
        refine add_le_add ?_ e3
        have : 0 ≤ 2 * C * loose z m + 2 * C * loose y m := by positivity
        calc _ ≤ 2 * coefficient i j ν R * (2 * C * loose z m + 2 * C * loose y m) := by gcongr
          _ ≤ _ := by gcongr
    _ ≤ _ := by
        have h8 : C * bent m y z ≤ C ^ 2 * bent m y z := by
          have : C ≤ C ^ 2 := by nlinarith
          gcongr
        nlinarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
