module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Arm

/-! A common neighborhood and one bound for every arm length. The endpoint factors are allowed to depend on the geometry of both separated words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Gain

open Slot Mark Filter
open scoped Topology

variable {κ : Type} {F : Frame κ} {o : F.Tables} (t : Gain F o) {η : Wide}
    {u γ C : ℝ} {w O : Family}

theorem uniform {I : Type*} {l : Filter I} {x : I → Table.Map F.Tone}
    (hx : Tendsto x l (𝓝 (F.slice t.sheet η.width))) :
    ∃ C > (0:ℝ), ∀ᶠ i in l, max 1 ‖F.put t.sheet η.width (x i)‖ ≤ C := by
  have ht := ((Slot.put_analytic t.sheet η _).continuousAt.tendsto.comp hx).norm
  refine ⟨max 1 (‖t.sheet‖ + 1),zero_lt_one.trans_le (le_max_left _ _),?_⟩
  rw [F.put_slice] at ht
  filter_upwards [ht.eventually_lt_const (lt_add_one _)] with i hi
  exact max_le_max le_rfl hi.le

theorem rate_eq {D : ℝ} (he : t.a = F.ratio.val^D / F.ratio.val^3) :
    t.rate = (1/4) * (F.ratio.val⁻¹)^D := by
  rw [rate,he,div_mul_cancel₀ _ (pow_ne_zero _ F.ratio.property.ne'),
    div_eq_mul_inv,Real.inv_rpow F.ratio.property.le]

variable [Fintype κ] {b : Mark.Book κ} {L : Mark.Space ℝ →ₗ[ℝ] ℝ}
    {D : Module.End ℝ (κ → ℝ)} {x : Table.Map F.Tone} {r : ℝ}

theorem marked (h : Room F u η γ) (he : F.ends = b.ends)
    (hd : ∀ y, gram F L (D y) = y) (hc : Dilates (moment L) F.ratio r)
    (hr : b.Printed L D F (t.actual η x)) (hx : max 1 ‖F.put t.sheet η.width x‖ ≤ C)
    (hw : ValidLocal F u w) (hp : Plain w) (hO : Mark.Book.Remote F O) (hq : Plain O)
    (n : ℕ) :
    |view L O ((panel F L D hd).marked n (word ℝ w))| ≤ t.cost η C O w * t.rate^n := by
  have hh := Mark.Book.pairing he hd hc h hr hO (b.socket_plain L D h.fit hO hq) ⟨w,hw⟩ (n+1)
  change t.actual η x (join O (Slot.arm F n w)) =
    view L O ((panel F L D hd).marked n (b.state L D F w)) at hh
  rw [b.plain L D h.fit hw.1 hp] at hh
  rw [← hh]
  exact t.arm_bound h hw O n x hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Gain
end
