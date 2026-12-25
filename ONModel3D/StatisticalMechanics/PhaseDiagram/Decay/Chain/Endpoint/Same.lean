module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Endpoint.Middle

/-! The third moment with two marks at one scale and the third mark at another scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {b x y z : Space} {ε δ s : ℝ} {L R : ℕ}

/-- The point `x` is far below or far above the scale `s` of `y` and `z`. -/
structure Aside (δ s : ℝ) (b x y z : Space) : Prop where
  small : δ ≤ 1 / 8
  nonneg : 0 ≤ δ
  scale : 0 < s
  pos : 0 < ‖x‖
  left : s ≤ ‖y‖ ∧ ‖y‖ ≤ 2 * s
  right : s ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * s
  side : ‖x‖ ≤ δ * s ∨ 2 * s ≤ δ * ‖x‖
  away : ‖x‖ ≤ δ * ‖b‖ ∧ 2 * s ≤ δ * ‖b‖

theorem Aside.swap (h : Aside δ s b x y z) : Aside δ s b x z y :=
  ⟨h.small,h.nonneg,h.scale,h.pos,h.right,h.left,h.side,h.away⟩

theorem Aside.pair (h : Aside δ s b x y z) : ‖x‖ ≤ δ * ‖y‖ ∨ ‖y‖ ≤ δ * ‖x‖ :=
  h.side.imp (fun h1 => h1.trans (mul_le_mul_of_nonneg_left h.left.1 h.nonneg)) h.left.2.trans

theorem Aside.loose_le (h : Aside δ s b x y z) : loose x y ≤ 1 := by
  have h1 := h.small
  have hy : 0 < ‖y‖ := h.scale.trans_le h.left.1
  rcases h.pair with h2 | h2
  · linarith [loose_scale h1 hy h2]
  · rw [loose_comm]
    linarith [loose_scale h1 h.pos h2]

theorem Aside.bent_le (h : Aside δ s b x y z) : bent x y z ≤ 1 := by
  have h1 := h.small
  have hy : 0 < ‖y‖ := h.scale.trans_le h.left.1
  have hz : 0 < ‖z‖ := h.scale.trans_le h.right.1
  rcases h.side with h2 | h2
  · linarith [bent_small h1 hy hz (h2.trans (mul_le_mul_of_nonneg_left h.left.1 h.nonneg))
      (h2.trans (mul_le_mul_of_nonneg_left h.right.1 h.nonneg))]
  · linarith [bent_large h1 h.pos (h.left.2.trans h2) (h.right.2.trans h2)]

theorem Aside.bent_side (h : Aside δ s b x y z) : bent y x z ≤ 5 * (s * ‖y - z‖⁻¹) := by
  have h1 := h.small
  have hs := h.scale
  have hx := h.pos
  have hy : 0 < ‖y‖ := h.scale.trans_le h.left.1
  have h3 := h.left.2
  have h4 := h.right.2
  have key : ‖y‖ * (‖x‖ + ‖z‖) * ‖y - x‖⁻¹ ≤ 5 * s := by
    rcases h.pair with h2 | h2
    · have h5 := inv_scale h1 hy h2
      rw [norm_sub_rev] at h5
      have h6 : ‖x‖ ≤ 1 / 4 * s := by nlinarith
      calc _ ≤ ‖y‖ * (1 / 4 * s + 2 * s) * (8 / 7 * ‖y‖⁻¹) := by gcongr
        _ = 18 / 7 * s := by field_simp; ring
        _ ≤ _ := by linarith
    · have h5 := inv_scale h1 hx h2
      have h6 : ‖z‖ ≤ ‖x‖ := by
        rcases h.side with h7 | h7
        · have := h.left.1
          nlinarith
        · nlinarith
      calc _ ≤ 2 * s * (‖x‖ + ‖x‖) * (8 / 7 * ‖x‖⁻¹) := by gcongr
        _ = 32 / 7 * s := by field_simp; ring
        _ ≤ _ := by linarith
  calc bent y x z = ‖y‖ * (‖x‖ + ‖z‖) * ‖y - x‖⁻¹ * ‖y - z‖⁻¹ := by unfold bent; ring
    _ ≤ 5 * s * ‖y - z‖⁻¹ := by gcongr
    _ = _ := by ring

theorem Aside.loose_near (h : Aside δ s b x y z) : loose y z ≤ 4 * (s * ‖y - z‖⁻¹) ^ 2 := by
  have hs := h.scale
  have h3 := h.left.2
  have h4 := h.right.2
  calc loose y z ≤ 2 * s * (2 * s) * (‖y - z‖⁻¹) ^ 2 := by unfold loose; gcongr
    _ = _ := by ring

/-- The price of two marks at one scale. -/
def crowding (s : ℝ) (y z : Space) : ℝ := 1 + s * ‖y - z‖⁻¹ + (s * ‖y - z‖⁻¹) ^ 2

theorem cost_same (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b x y z : Space) (ε δ s : ℝ) (L : ℕ), 0 < ε → Aside δ s b x y z →
      Posed L ε [0,b,x,y,z] → ∀ η : ℝ, 0 < η → ∀ᶠ R in atTop,
        ‖x‖ * ‖y‖ * ‖z‖ * ‖b‖ * cost i j ν R 0 b x y z ≤ C * crowding s y z + η := by
  obtain ⟨C,hC,h1⟩ := exists_tamed h hij hf
  refine ⟨10 * C ^ 2,by positivity,fun b x y z ε δ s L hε hA hF η hη => ?_⟩
  have t1 := h1 x y z ε L hε (hF.sublist (by simp))
  have t2 := h1 y x z ε L hε ((hF.sublist (d := [x,y,z]) (by simp)).perm (.swap _ _ _))
  have t3 := h1 z x y ε L hε ((hF.sublist (d := [x,y,z]) (by simp)).perm
    (List.perm_append_comm (l₁ := [x,y]) (l₂ := [z])))
  have h2 := (posed_cost h hij hf hε hF).const_mul (‖x‖ * ‖y‖ * ‖z‖ * ‖b‖)
  rw [mul_zero] at h2
  have hs := hA.scale
  have hδ := hA.small
  have x0 := hA.pos
  have y0 : 0 < ‖y‖ := hs.trans_le hA.left.1
  have z0 : 0 < ‖z‖ := hs.trans_le hA.right.1
  have b0 : 0 < ‖b‖ := by
    by_contra! h3
    linarith [hA.away.2,mul_nonpos_of_nonneg_of_nonpos hA.nonneg h3]
  have r1 := abs_le.mp (far_ratio (by linarith) b0 hA.away.1)
  have r2 := abs_le.mp (far_ratio (by linarith) b0 (hA.left.2.trans hA.away.2))
  have r3 := abs_le.mp (far_ratio (by linarith) b0 (hA.right.2.trans hA.away.2))
  have l1 := hA.loose_le
  have l2 := hA.swap.loose_le
  have l3 := hA.loose_near
  have b1 := hA.bent_le
  have b2 := hA.bent_side
  have b3 := hA.swap.bent_side
  rw [norm_sub_rev] at b3
  filter_upwards [t1,t2,t3,h2.eventually_le_const hη] with R t1 t2 t3 h3
  have o1 := t1.order_le hC y0 z0 (b := b) (by linarith) (by linarith)
  have o2 := t2.order_le hC x0 z0 (b := b) (by linarith) (by linarith)
  have o3 := t3.order_le hC x0 y0 (b := b) (by linarith) (by linarith)
  rw [loose_comm z x,loose_comm y x] at o1
  rw [loose_comm z y] at o2
  set t := s * ‖y - z‖⁻¹
  have ht : 0 ≤ t := by positivity
  have hC2 : 0 ≤ 4 * C ^ 2 := by positivity
  have o1' := o1.trans (mul_le_mul_of_nonneg_left (by linarith : _ ≤ (3:ℝ)) hC2)
  have o2' := o2.trans (mul_le_mul_of_nonneg_left (by linarith : _ ≤ 4 * t ^ 2 + 1 + 5 * t) hC2)
  have o3' := o3.trans (mul_le_mul_of_nonneg_left (by linarith : _ ≤ 4 * t ^ 2 + 1 + 5 * t) hC2)
  have k1 : ‖x‖ * ‖y‖ * ‖z‖ * ‖b‖ * cost i j ν R 0 b x y z = ‖x‖ * ‖y‖ * ‖z‖ * ‖b‖ *
      (cost i j ν R 0 b x y z - (order i j ν L ε R 0 b x y z + order i j ν L ε R 0 b y x z +
        order i j ν L ε R 0 b z x y) / 8) + (‖x‖ * ‖y‖ * ‖z‖ * ‖b‖ * order i j ν L ε R 0 b x y z +
          ‖y‖ * ‖x‖ * ‖z‖ * ‖b‖ * order i j ν L ε R 0 b y x z +
            ‖z‖ * ‖x‖ * ‖y‖ * ‖b‖ * order i j ν L ε R 0 b z x y) / 8 := by ring
  have k2 : 0 ≤ C ^ 2 * t := by positivity
  have k3 : 0 ≤ C ^ 2 * t ^ 2 := by positivity
  have k4 : 0 ≤ C ^ 2 := by positivity
  rw [k1,crowding]
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
