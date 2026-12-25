module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Endpoint.Twin
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Endpoint.Ordered

/-! The mean of the weighted third moment with two marks of one scale is bounded by a constant
which does not depend on the stage. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {q₀ b : Space} {κ δ ε : ℝ} {L n : ℕ}

/-- The position of one mark. -/
structure Shelled (b : Space) (κ δ : ℝ) (k : ℕ) (x : Space) : Prop where
  low : rung κ δ k ≤ ‖x‖
  high : k ≠ 0 → ‖x‖ ≤ 2 * rung κ δ k
  end_le : ‖x‖ ≤ δ * ‖b‖
  zero : ∀ a, x a ≠ 0
  far : ∀ a, x a ≠ b a

theorem shelled (hS : Steps q₀ b κ δ) (k : ℕ) : ∀ᵐ x ∂shellLaw q₀ κ δ k, Shelled b κ δ k x := by
  have hv : shellLaw q₀ κ δ k ≪ volume := dust_volume _ (hS.rung_pos k).ne'
  have h1 (a : Fin 3) (t : ℝ) : ∀ᵐ x ∂shellLaw q₀ κ δ k, x a ≠ t := hv.ae_le (plane_null a t)
  have h2 : ∀ᵐ x ∂shellLaw q₀ κ δ k, rung κ δ k ≤ ‖x - if k = 0 then q₀ else 0‖ ∧
      ‖x - if k = 0 then q₀ else 0‖ ≤ 2 * rung κ δ k := dust_shell _ (hS.rung_pos k)
  have h3 : rung κ δ 0 = κ := by simp [rung]
  filter_upwards [h2,ae_all_iff.mpr fun a => h1 a 0,ae_all_iff.mpr fun a => h1 a (b a)] with x g1 g2 g3
  by_cases hk : k = 0
  · subst hk
    simp only [ite_true,h3] at g1
    have h4 := norm_sub_norm_le q₀ x
    rw [norm_sub_rev] at h4
    refine ⟨by rw [h3]; linarith [hS.base],fun h => absurd rfl h,le_trans ?_ hS.away,g2,g3⟩
    linarith [norm_le_norm_sub_add x q₀,hS.base,hS.top]
  · simp only [hk,ite_false,sub_zero] at g1
    refine ⟨g1.1,fun _ => g1.2,le_trans (g1.2.trans ?_) hS.away,g2,g3⟩
    have h4 := hS.rung_anti (Nat.zero_le k)
    rw [h3] at h4
    linarith [hS.base,hS.top]

/-- A bound of the inner integral bounds the mean. -/
theorem iterated_le {μ₁ μ₂ μ₃ : Measure Space} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [IsProbabilityMeasure μ₃] {f : Space × Space × Space → ℝ} (hf : Integrable f (μ₁.prod (μ₂.prod μ₃)))
    {B : ℝ} (h : ∀ x y, ∫ z, f (x,y,z) ∂μ₃ ≤ B) : ∫ w, f w ∂μ₁.prod (μ₂.prod μ₃) ≤ B := by
  rw [integral_prod _ hf]
  have h1 : ∀ᵐ x ∂μ₁, ∫ w, f (x,w) ∂μ₂.prod μ₃ ≤ B := by
    filter_upwards [hf.prod_right_ae] with x hx
    rw [integral_prod _ hx]
    refine (integral_mono_ae hx.integral_prod_left (integrable_const B) (.of_forall fun y => h x y)).trans_eq
      (by simp)
  exact (integral_mono_ae hf.integral_prod_left (integrable_const B) h1).trans_eq (by simp)

/-- Three marks, the last two of one scale. -/
structure Twinned (b : Space) (κ δ : ℝ) (s k : ℕ) (w : Space × Space × Space) : Prop where
  one : Shelled b κ δ s w.1
  two : Shelled b κ δ k w.2.1
  three : Shelled b κ δ k w.2.2
  left : ∀ a, w.1 a ≠ w.2.1 a
  right : ∀ a, w.1 a ≠ w.2.2 a
  pair : ∀ a, w.2.1 a ≠ w.2.2 a

theorem twinned (hS : Steps q₀ b κ δ) (s k : ℕ) : ∀ᵐ w ∂(shellLaw q₀ κ δ s).prod
    ((shellLaw q₀ κ δ k).prod (shellLaw q₀ κ δ k)), Twinned b κ δ s k w := by
  have hv (k : ℕ) : shellLaw q₀ κ δ k ≪ volume := dust_volume _ (hS.rung_pos k).ne'
  have hp (k l : ℕ) : ∀ᵐ p ∂(shellLaw q₀ κ δ k).prod (shellLaw q₀ κ δ l), ∀ a : Fin 3,
      p.1 a ≠ 0 ∧ p.2 a ≠ 0 ∧ p.1 a ≠ p.2 a := ((hv k).prod (hv l)).ae_le ae_generic
  have f1 := Measure.quasiMeasurePreserving_fst (μ := shellLaw q₀ κ δ s)
    (ν := (shellLaw q₀ κ δ k).prod (shellLaw q₀ κ δ k))
  have f2 := Measure.quasiMeasurePreserving_snd (μ := shellLaw q₀ κ δ s)
    (ν := (shellLaw q₀ κ δ k).prod (shellLaw q₀ κ δ k))
  have f3 := Measure.quasiMeasurePreserving_fst (μ := shellLaw q₀ κ δ k) (ν := shellLaw q₀ κ δ k)
  have f4 := Measure.quasiMeasurePreserving_snd (μ := shellLaw q₀ κ δ k) (ν := shellLaw q₀ κ δ k)
  have f5 : QuasiMeasurePreserving (fun w : Space × Space × Space => (w.1,w.2.1))
      ((shellLaw q₀ κ δ s).prod ((shellLaw q₀ κ δ k).prod (shellLaw q₀ κ δ k)))
        ((shellLaw q₀ κ δ s).prod (shellLaw q₀ κ δ k)) :=
    ((MeasurePreserving.id _).prod measurePreserving_fst).quasiMeasurePreserving
  have f6 : QuasiMeasurePreserving (fun w : Space × Space × Space => (w.1,w.2.2))
      ((shellLaw q₀ κ δ s).prod ((shellLaw q₀ κ δ k).prod (shellLaw q₀ κ δ k)))
        ((shellLaw q₀ κ δ s).prod (shellLaw q₀ κ δ k)) :=
    ((MeasurePreserving.id _).prod measurePreserving_snd).quasiMeasurePreserving
  filter_upwards [f1.ae (shelled hS s),(f3.comp f2).ae (shelled hS k),(f4.comp f2).ae (shelled hS k),
    f5.ae (hp s k),f6.ae (hp s k),f2.ae (hp k k)] with w g1 g2 g3 g4 g5 g6
  exact ⟨g1,g2,g3,fun a => (g4 a).2.2,fun a => (g5 a).2.2,fun a => (g6 a).2.2⟩

variable {s k : ℕ} {w : Space × Space × Space}

theorem Twinned.aside (h : Twinned b κ δ s k w) (hS : Steps q₀ b κ δ) (hsk : s ≠ k) (hk : k ≠ 0) :
    Aside δ (rung κ δ k) b w.1 w.2.1 w.2.2 := by
  have hr := hS.rung_pos k
  refine ⟨hS.small,hS.pos.le,hr,(hS.rung_pos s).trans_le h.one.low,⟨h.two.low,h.two.high hk⟩,
    ⟨h.three.low,h.three.high hk⟩,?_,h.one.end_le,?_⟩
  · rcases lt_or_gt_of_ne hsk with h1 | h1
    · exact .inr ((hS.rung_le h1).trans (mul_le_mul_of_nonneg_left h.one.low hS.pos.le))
    · exact .inl ((h.one.high (by omega)).trans (hS.rung_le h1))
  · refine le_trans ?_ hS.away
    have h2 := hS.rung_anti (Nat.zero_le k)
    have h3 : rung κ δ 0 = κ := by simp [rung]
    rw [h3] at h2
    linarith [hS.base,hS.top]

/-- The distances of three marks, the last two of one scale. -/
theorem Twinned.loosely {s k : Fin n} (h : Twinned b κ δ s k w) (hS : Staged q₀ b κ δ ε L n)
    (hsk : s ≠ k) (hk : (k : ℕ) ≠ 0) : Loosely (6 * ε) ‖b‖ b w.1 w.2.1 w.2.2 := by
  have hs := hS.steps.small
  have hε := hS.pos
  have ha := h.aside hS.steps (fun e => hsk (Fin.ext e)) hk
  have lo (k : Fin n) : 8 * ε ≤ rung κ δ k := hS.fine.trans (hS.steps.rung_anti k.isLt.le)
  have x0 := (lo s).trans h.one.low
  have y0 := (lo k).trans h.two.low
  have z0 := (lo k).trans h.three.low
  have hi {p : Space} (hp : ‖p‖ ≤ δ * ‖b‖) : ‖p‖ ≤ 1 / 8 * ‖b‖ :=
    hp.trans (mul_le_mul_of_nonneg_right hs (norm_nonneg b))
  have x1 := hi h.one.end_le
  have y1 := hi h.two.end_le
  have z1 := hi h.three.end_le
  have gap {p q : Space} (hp : 8 * ε ≤ ‖p‖) (hq : 8 * ε ≤ ‖q‖) (hpq : ‖p‖ ≤ δ * ‖q‖ ∨ ‖q‖ ≤ δ * ‖p‖) :
      6 * ε ≤ ‖p - q‖ := by
    rcases hpq with h1 | h1
    · have := norm_sub_norm_le q p
      rw [norm_sub_rev] at this
      have : ‖p‖ ≤ 1 / 8 * ‖q‖ := h1.trans (mul_le_mul_of_nonneg_right hs (norm_nonneg q))
      linarith
    · have := norm_sub_norm_le p q
      have : ‖q‖ ≤ 1 / 8 * ‖p‖ := h1.trans (mul_le_mul_of_nonneg_right hs (norm_nonneg p))
      linarith
  have bg {p : Space} (hp : ‖p‖ ≤ 1 / 8 * ‖b‖) (hp' : 8 * ε ≤ ‖p‖) : 6 * ε ≤ ‖b - p‖ := by
    have := norm_sub_norm_le b p
    linarith
  exact ⟨⟨le_rfl,by linarith,by linarith,by linarith⟩,⟨by linarith,by linarith,by linarith,by linarith⟩,
    ⟨bg x1 x0,bg y1 y0,bg z1 z0⟩,⟨gap x0 y0 ha.pair,gap x0 z0 ha.swap.pair⟩⟩

/-- All five points are apart when the two marks are. -/
theorem Loosely.wide {e : ℝ} {x y z : Space} (h : Loosely (6 * ε) ‖b‖ b x y z) (he : 0 < e) (heε : e ≤ ε)
    (hyz : 6 * e ≤ ‖y - z‖) (hL : 4 * ‖b‖ + 3 * ε < L) : Wide L e [0,b,x,y,z] := by
  obtain ⟨⟨s1,s2,s3,s4⟩,⟨o1,o2,o3,o4⟩,⟨f1,f2,f3⟩,⟨g1,g2⟩⟩ := h
  have n0 := norm_nonneg b
  simp only [Wide,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,List.pairwise_cons,
    IsEmpty.forall_iff,implies_true,List.Pairwise.nil,and_true,zero_sub,norm_neg,norm_zero]
  refine ⟨⟨?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_⟩,?_⟩ <;> linarith

theorem Twinned.posed {e : ℝ} (h : Twinned b κ δ s k w) (hS : Steps q₀ b κ δ)
    (h1 : Loosely (6 * ε) ‖b‖ b w.1 w.2.1 w.2.2) (he : 0 < e) (heε : e ≤ ε)
    (hyz : 6 * e ≤ ‖w.2.1 - w.2.2‖) (hL : 4 * ‖b‖ + 3 * ε < L) : Posed L e [0,b,w.1,w.2.1,w.2.2] := by
  obtain ⟨⟨s1,s2,s3,s4⟩,⟨o1,o2,o3,o4⟩,⟨f1,f2,f3⟩,⟨g1,g2⟩⟩ := h1
  have n0 := norm_nonneg b
  simp only [Posed,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,List.pairwise_cons,
    IsEmpty.forall_iff,implies_true,List.Pairwise.nil,and_true,zero_sub,norm_neg,norm_zero]
  refine ⟨⟨?_,?_,?_,?_,?_⟩,⟨⟨fun a => (hS.split a).symm,?_⟩,⟨fun a => (h.one.zero a).symm,?_⟩,
    ⟨fun a => (h.two.zero a).symm,?_⟩,⟨fun a => (h.three.zero a).symm,?_⟩⟩,
    ⟨⟨fun a => (h.one.far a).symm,?_⟩,⟨fun a => (h.two.far a).symm,?_⟩,⟨fun a => (h.three.far a).symm,?_⟩⟩,
    ⟨⟨h.left,?_⟩,⟨h.right,?_⟩⟩,⟨h.pair,?_⟩⟩ <;> linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
