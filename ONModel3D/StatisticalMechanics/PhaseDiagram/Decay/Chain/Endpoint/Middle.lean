module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Endpoint.Third

/-! The third moment of the marks at three different scales, and with two marks at one scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {b m p q u v w x y z : Space} {ε δ s : ℝ} {L R : ℕ} {c d : List Space}

theorem Posed.perm (h : Posed L ε c) (hp : c.Perm d) : Posed L ε d :=
  ⟨fun p hq => h.1 p (hp.mem_iff.mpr hq),h.2.perm hp fun h => ⟨h.1.symm,by
    rw [norm_sub_rev]
    exact h.2⟩⟩

theorem loose_comm (p q : Space) : loose p q = loose q p := by
  rw [loose,loose,norm_sub_rev,mul_comm ‖p‖]

theorem inv_scale (hδ : δ ≤ 1 / 8) (hq : 0 < ‖q‖) (h : ‖p‖ ≤ δ * ‖q‖) :
    ‖p - q‖⁻¹ ≤ 8 / 7 * ‖q‖⁻¹ := by
  have h1 : 7 / 8 * ‖q‖ ≤ ‖p - q‖ := by
    have := norm_sub_norm_le q p
    rw [norm_sub_rev] at this
    nlinarith
  refine (inv_anti₀ (by positivity) h1).trans_eq ?_
  rw [mul_inv]
  norm_num

theorem loose_scale (hδ : δ ≤ 1 / 8) (hq : 0 < ‖q‖) (h : ‖p‖ ≤ δ * ‖q‖) : loose p q ≤ 2 * δ := by
  have h0 := norm_nonneg p
  have h1 := inv_scale hδ hq h
  have hδ0 : 0 ≤ δ := by
    by_contra! h2
    nlinarith
  calc loose p q ≤ δ * ‖q‖ * ‖q‖ * (8 / 7 * ‖q‖⁻¹) ^ 2 := by unfold loose; gcongr
    _ = 64 / 49 * δ := by field_simp; ring
    _ ≤ _ := by linarith

/-- The mark in the middle is the smallest one. -/
theorem bent_small (hδ : δ ≤ 1 / 8) (hp : 0 < ‖p‖) (hq : 0 < ‖q‖) (h : ‖m‖ ≤ δ * ‖p‖)
    (h' : ‖m‖ ≤ δ * ‖q‖) : bent m p q ≤ 4 * δ := by
  have h0 := norm_nonneg m
  have h1 := inv_scale hδ hp h
  have h2 := inv_scale hδ hq h'
  have hδ0 : 0 ≤ δ := by
    by_contra! h2
    nlinarith
  calc bent m p q ≤ ‖m‖ * (‖p‖ + ‖q‖) * ((8 / 7 * ‖p‖⁻¹) * (8 / 7 * ‖q‖⁻¹)) := by
        unfold bent; gcongr
    _ = 64 / 49 * (‖m‖ * ‖q‖⁻¹ + ‖m‖ * ‖p‖⁻¹) := by field_simp; ring
    _ ≤ 64 / 49 * (δ * ‖q‖ * ‖q‖⁻¹ + δ * ‖p‖ * ‖p‖⁻¹) := by gcongr
    _ = 128 / 49 * δ := by field_simp; ring
    _ ≤ _ := by linarith

/-- The mark in the middle is the largest one. -/
theorem bent_large (hδ : δ ≤ 1 / 8) (hm : 0 < ‖m‖) (h : ‖p‖ ≤ δ * ‖m‖) (h' : ‖q‖ ≤ δ * ‖m‖) :
    bent m p q ≤ 4 * δ := by
  have h1 := inv_scale hδ hm h
  have h2 := inv_scale hδ hm h'
  rw [norm_sub_rev] at h1 h2
  have hδ0 : 0 ≤ δ := by
    by_contra! h2
    nlinarith [norm_nonneg p]
  calc bent m p q ≤ ‖m‖ * (δ * ‖m‖ + δ * ‖m‖) * ((8 / 7 * ‖m‖⁻¹) * (8 / 7 * ‖m‖⁻¹)) := by
        unfold bent; gcongr
    _ = 128 / 49 * δ := by field_simp; ring
    _ ≤ _ := by linarith

/-- The weight of the main chain is close to one. -/
theorem main_weight (hδ : δ ≤ 1 / 8) (hu : 0 < ‖u‖) (hv : 0 < ‖v‖) (hb : 0 < ‖b‖)
    (h1 : ‖w‖ ≤ δ * ‖u‖) (h2 : ‖u‖ ≤ δ * ‖v‖) (h3 : ‖v‖ ≤ δ * ‖b‖) :
    |‖u‖ * ‖v‖ * (‖b‖ * ‖b - v‖⁻¹) * (‖u - w‖⁻¹ * ‖u - v‖⁻¹) - 1| ≤ 12 * δ := by
  have e1 := abs_le.mp (far_ratio (by linarith) hu h1)
  have e2 := abs_le.mp (far_ratio (by linarith) hv h2)
  rw [norm_sub_rev] at e2
  have e3 := abs_le.mp (far_ratio (by linarith) hb h3)
  have hδ0 : 0 ≤ δ := by
    by_contra! h2
    nlinarith [norm_nonneg w]
  rw [show ‖u‖ * ‖v‖ * (‖b‖ * ‖b - v‖⁻¹) * (‖u - w‖⁻¹ * ‖u - v‖⁻¹) =
    (‖u‖ * ‖u - w‖⁻¹) * (‖v‖ * ‖u - v‖⁻¹) * (‖b‖ * ‖b - v‖⁻¹) by ring]
  set r := ‖u‖ * ‖u - w‖⁻¹
  set s := ‖v‖ * ‖u - v‖⁻¹
  set t := ‖b‖ * ‖b - v‖⁻¹
  have r0 : 1 - 2 * δ ≤ r := by linarith
  have s0 : 1 - 2 * δ ≤ s := by linarith
  have t0 : 1 - 2 * δ ≤ t := by linarith
  have k : 0 ≤ 1 - 2 * δ := by linarith
  have f1 : (1 - 2 * δ) * (1 - 2 * δ) * (1 - 2 * δ) ≤ r * s * t := by gcongr
  have f2 : r * s * t ≤ (1 + 2 * δ) * (1 + 2 * δ) * (1 + 2 * δ) := by
    have : 0 ≤ s := k.trans s0
    have : 0 ≤ t := k.trans t0
    gcongr <;> linarith
  have g2 : δ ^ 2 ≤ δ / 8 := by nlinarith
  have g3 : δ ^ 3 ≤ δ / 64 := by nlinarith [mul_nonneg hδ0 (sq_nonneg δ)]
  have g4 : 0 ≤ δ ^ 2 := by positivity
  have g5 : 0 ≤ δ ^ 3 := by positivity
  rw [abs_le]
  constructor <;> nlinarith

/-- The points of three scales. -/
structure Graded (δ : ℝ) (b w u v : Space) : Prop where
  small : δ ≤ 1 / 8
  one : 0 < ‖w‖
  two : ‖w‖ ≤ δ * ‖u‖
  three : ‖u‖ ≤ δ * ‖v‖
  four : ‖v‖ ≤ δ * ‖b‖

theorem Graded.nonneg (h : Graded δ b w u v) : 0 ≤ δ := by
  by_contra! h2
  have := h.one
  have := h.two
  nlinarith [norm_nonneg u]

theorem Graded.up (h : Graded δ b w u v) : 0 < ‖u‖ := by
  by_contra! h2
  have h3 := le_antisymm h2 (norm_nonneg u)
  have := h.two
  rw [h3,mul_zero] at this
  linarith [h.one]

theorem Graded.top (h : Graded δ b w u v) : 0 < ‖v‖ := by
  by_contra! h2
  have h3 := le_antisymm h2 (norm_nonneg v)
  have := h.three
  rw [h3,mul_zero] at this
  linarith [h.up]

theorem Graded.end_pos (h : Graded δ b w u v) : 0 < ‖b‖ := by
  by_contra! h2
  have h3 := le_antisymm h2 (norm_nonneg b)
  have := h.four
  rw [h3,mul_zero] at this
  linarith [h.top]

theorem Graded.skip (h : Graded δ b w u v) : ‖w‖ ≤ δ * ‖v‖ ∧ ‖u‖ ≤ δ * ‖b‖ ∧ ‖w‖ ≤ δ * ‖b‖ := by
  have h0 := h.nonneg
  have h1 := h.small
  have h2 := h.three
  have h3 := h.four
  have h4 := h.top
  have h5 := h.end_pos
  have e1 : ‖w‖ ≤ δ * ‖v‖ := h.two.trans (by gcongr; nlinarith)
  exact ⟨e1,h2.trans (by gcongr; nlinarith),e1.trans (by gcongr; nlinarith)⟩

theorem bent_scale (hδ : δ ≤ 1 / 8) (h : Graded δ b w u v) :
    ‖u‖ * ‖w‖ * (‖u - w‖⁻¹ * ‖u - v‖⁻¹) ≤ 2 * δ := by
  have i1 := inv_scale hδ h.up h.two
  have i2 := inv_scale hδ h.top h.three
  have hδ0 := h.nonneg
  have u0 := h.up
  have v0 := h.top
  rw [norm_sub_rev] at i1
  calc _ ≤ ‖u‖ * (δ * ‖v‖) * ((8 / 7 * ‖u‖⁻¹) * (8 / 7 * ‖v‖⁻¹)) := by
        gcongr
        exact h.skip.1
    _ = 64 / 49 * δ := by field_simp; ring
    _ ≤ _ := by linarith

/-- The order with the middle scale in the middle. -/
theorem Tamed.middle {C : ℝ} (t : Tamed i j ν L ε R C u w v) (hC : 1 ≤ C) (h : Graded δ b w u v)
    (hd : 0 < ‖u - w‖) (hd' : 0 < ‖u - v‖) :
    ‖u‖ * ‖w‖ * ‖v‖ * ‖b‖ * order i j ν L ε R 0 b u w v ≤
      8 * (coefficient i j ν R ^ 3 * sweep i j ν L ε R u w v) + 16 * C * δ + 16 * C ^ 2 * δ := by
  have hδ := h.small
  have hδ0 := h.nonneg
  have u0 := h.up
  have v0 := h.top
  have b0 := h.end_pos
  obtain ⟨-,-,hwb⟩ := h.skip
  have r1 := abs_le.mp (far_ratio (by linarith) b0 hwb)
  have r3 := abs_le.mp (far_ratio (by linarith) b0 h.four)
  have l2 := loose_scale hδ u0 h.two
  have l3 := loose_scale hδ v0 h.three
  have hm := main_weight hδ u0 v0 b0 h.two h.three h.four
  rw [order_weight h.one v0]
  obtain ⟨p1,p2,⟨p3,p4⟩,⟨p5,p6⟩,p7⟩ := t
  set α := coefficient i j ν R
  set F := fork i j ν L ε R u w v
  have e1 : ‖v‖ * ‖u‖ * (‖b‖ * ‖b - w‖⁻¹) * bare i j ν R v u ≤ 4 * C * δ := by
    calc _ ≤ ‖v‖ * ‖u‖ * 2 * (C * (‖v - u‖⁻¹) ^ 2) := by gcongr; linarith
      _ = 2 * C * loose u v := by rw [loose_comm,loose]; ring
      _ ≤ 2 * C * (2 * δ) := by gcongr
      _ = _ := by ring
  have e2 : ‖w‖ * ‖u‖ * (‖b‖ * ‖b - v‖⁻¹) * bare i j ν R w u ≤ 4 * C * δ := by
    calc _ ≤ ‖w‖ * ‖u‖ * 2 * (C * (‖w - u‖⁻¹) ^ 2) := by gcongr; linarith
      _ = 2 * C * loose w u := by rw [loose]; ring
      _ ≤ 2 * C * (2 * δ) := by gcongr
      _ = _ := by ring
  have hF : |‖u - w‖ * ‖u - v‖ * F| ≤ C := by
    rw [abs_mul,abs_of_pos (mul_pos hd hd')]
    calc _ ≤ ‖u - w‖ * ‖u - v‖ * (C * (‖u - w‖⁻¹ * ‖u - v‖⁻¹)) := by gcongr
      _ = C := by field_simp
  have e3 : ‖u‖ * ‖v‖ * (‖b‖ * ‖b - v‖⁻¹) * F ≤ ‖u - w‖ * ‖u - v‖ * F + 12 * C * δ := by
    have h4 : ‖u‖ * ‖v‖ * (‖b‖ * ‖b - v‖⁻¹) * F - ‖u - w‖ * ‖u - v‖ * F =
        (‖u‖ * ‖v‖ * (‖b‖ * ‖b - v‖⁻¹) * (‖u - w‖⁻¹ * ‖u - v‖⁻¹) - 1) * (‖u - w‖ * ‖u - v‖ * F) := by
      field_simp
    have h5 := le_abs_self (‖u‖ * ‖v‖ * (‖b‖ * ‖b - v‖⁻¹) * F - ‖u - w‖ * ‖u - v‖ * F)
    rw [h4,abs_mul] at h5
    have h6 := mul_le_mul hm hF (abs_nonneg _) (by positivity)
    linarith
  have e4 : ‖u‖ * ‖w‖ * (‖b‖ * ‖b - w‖⁻¹) * F ≤ 4 * C * δ := by
    have h1 := bent_scale hδ h
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_of_nonneg (by positivity)]
    calc _ ≤ ‖u‖ * ‖w‖ * 2 * (C * (‖u - w‖⁻¹ * ‖u - v‖⁻¹)) := by gcongr; linarith
      _ = 2 * C * (‖u‖ * ‖w‖ * (‖u - w‖⁻¹ * ‖u - v‖⁻¹)) := by ring
      _ ≤ 2 * C * (2 * δ) := by gcongr
      _ = _ := by ring
  have e5 : 8 * (α ^ 3 * sweep i j ν L ε R u w v) = ‖u - w‖ * ‖u - v‖ * F := by
    rw [sweep]
    change 8 * (α ^ 3 * (‖u - w‖ * ‖u - v‖ * F / (8 * α ^ 3))) = _
    field_simp
  have e6 : 2 * α * (‖v‖ * ‖u‖ * (‖b‖ * ‖b - w‖⁻¹) * bare i j ν R v u +
      ‖w‖ * ‖u‖ * (‖b‖ * ‖b - v‖⁻¹) * bare i j ν R w u) ≤ 2 * C * (4 * C * δ + 4 * C * δ) := by
    have : 0 ≤ ‖v‖ * ‖u‖ * (‖b‖ * ‖b - w‖⁻¹) * bare i j ν R v u +
      ‖w‖ * ‖u‖ * (‖b‖ * ‖b - v‖⁻¹) * bare i j ν R w u := by positivity
    exact mul_le_mul (by linarith) (add_le_add e1 e2) this (by positivity)
  rw [e5,add_mul]
  linarith

/-- The third moment at three scales. -/
theorem cost_point (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b w u v : Space) (ε δ : ℝ) (L : ℕ), 0 < ε → Graded δ b w u v →
      Posed L ε [0,b,w,u,v] → ∀ η : ℝ, 0 < η → ∀ᶠ R in atTop,
        ‖w‖ * ‖u‖ * ‖v‖ * ‖b‖ * cost i j ν R 0 b w u v ≤
          coefficient i j ν R ^ 3 * sweep i j ν L ε R u w v + C * δ + η := by
  obtain ⟨C,hC,h1⟩ := exists_tamed h hij hf
  refine ⟨20 * C ^ 2,by positivity,fun b w u v ε δ L hε hG hF η hη => ?_⟩
  have t1 := h1 w u v ε L hε (hF.sublist (by simp))
  have t2 := h1 u w v ε L hε ((hF.sublist (d := [w,u,v]) (by simp)).perm (.swap _ _ _))
  have t3 := h1 v w u ε L hε ((hF.sublist (d := [w,u,v]) (by simp)).perm
    (List.perm_append_comm (l₁ := [w,u]) (l₂ := [v])))
  have h2 := (posed_cost h hij hf hε hF).const_mul (‖w‖ * ‖u‖ * ‖v‖ * ‖b‖)
  rw [mul_zero] at h2
  have hF' := hF.sublist (d := [w,u,v]) (by simp)
  simp only [Posed,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
    List.pairwise_cons,IsEmpty.forall_iff,implies_true,List.Pairwise.nil,and_true] at hF'
  obtain ⟨-,⟨⟨-,d1⟩,-,d2⟩,-,d3⟩ := hF'
  have hδ := hG.small
  have hδ0 := hG.nonneg
  have w0 := hG.one
  have u0 := hG.up
  have v0 := hG.top
  have b0 := hG.end_pos
  obtain ⟨hwv,hub,hwb⟩ := hG.skip
  have r1 := abs_le.mp (far_ratio (by linarith) b0 hwb)
  have r2 := abs_le.mp (far_ratio (by linarith) b0 hub)
  have r3 := abs_le.mp (far_ratio (by linarith) b0 hG.four)
  have l1 := loose_scale hδ v0 hwv
  have l2 := loose_scale hδ u0 hG.two
  have l3 := loose_scale hδ v0 hG.three
  have b1 := bent_small hδ u0 v0 hG.two hwv
  have b3 := bent_large hδ v0 hwv hG.three
  filter_upwards [t1,t2,t3,h2.eventually_le_const hη] with R t1 t2 t3 h3
  have o1 := t1.order_le hC u0 v0 (b := b) (by linarith) (by linarith)
  have o3 := t3.order_le hC w0 u0 (b := b) (by linarith) (by linarith)
  have o2 := t2.middle hC hG (by rw [norm_sub_rev]; linarith) (by linarith)
  rw [loose_comm v w,loose_comm u w] at o1
  have hCδ : C * δ ≤ C ^ 2 * δ := by
    have : C ≤ C ^ 2 := by nlinarith
    gcongr
  have o1' : ‖w‖ * ‖u‖ * ‖v‖ * ‖b‖ * order i j ν L ε R 0 b w u v ≤ 4 * C ^ 2 * (8 * δ) :=
    o1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have o3' : ‖v‖ * ‖w‖ * ‖u‖ * ‖b‖ * order i j ν L ε R 0 b v w u ≤ 4 * C ^ 2 * (8 * δ) :=
    o3.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have k1 : ‖w‖ * ‖u‖ * ‖v‖ * ‖b‖ * cost i j ν R 0 b w u v = ‖w‖ * ‖u‖ * ‖v‖ * ‖b‖ *
      (cost i j ν R 0 b w u v - (order i j ν L ε R 0 b w u v + order i j ν L ε R 0 b u w v +
        order i j ν L ε R 0 b v w u) / 8) + (‖w‖ * ‖u‖ * ‖v‖ * ‖b‖ * order i j ν L ε R 0 b w u v +
          ‖u‖ * ‖w‖ * ‖v‖ * ‖b‖ * order i j ν L ε R 0 b u w v +
            ‖v‖ * ‖w‖ * ‖u‖ * ‖b‖ * order i j ν L ε R 0 b v w u) / 8 := by ring
  have k2 : 0 ≤ C ^ 2 * δ := by positivity
  rw [k1]
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
