module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Slice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Response

/-! The high price cancels on ordinary readout, simultaneously for every direction and every pair of widths in a common neighborhood. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Gain

open Filter
open Table (Map)
open scoped Topology

variable {κ : Type} {F : Frame κ} {o : F.Tables} {t : Gain F o} {r : ℕ}
    {S : F.Quantity o (Family × Fin r)}

structure Reading (t : Gain F o) (S : F.Quantity o (Family × Fin r)) where
  symbol : F.Quantity t.sheet (Family × Fin r)
  weight : symbol.weight = S.weight
  form : ∀ V p, Legal F.protect F.ratio.val p.1.2 →
    symbol.form (boost t.a V) p = t.a^(total p.1) * S.form V p

theorem reading [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ]
    {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {N : Tuning κ} {V : Family → ℝ} (t : Gain F o) (s : F.Solvable ι N r o V) (hf : Fit F) :
    Nonempty (Reading t s.response) := by
  obtain ⟨T,hw,hh⟩ := t.response s hf
  exact ⟨T,hw,hh⟩

namespace Reading

variable (d : Reading t S)

theorem along : ∀ᶠ y in 𝓝 t.sheet, ∀ (u : Wide) (i : F.Tone) (l : Fin r),
    (t.a⁻¹)^total i.val.val * d.symbol.map y (u,(i.val.val,l)) =
      S.map (discount t.one y) (u,(i.val.val,l)) := by
  have ht : Tendsto (discount t.one) (𝓝 t.sheet) (𝓝 o) := by
    simpa only [t.base] using (discount t.one).continuous.tendsto t.sheet
  filter_upwards [d.symbol.eval,ht.eventually S.eval] with y hy hx u i l
  refine mul_right_cancel₀ (S.weight.level_pos u (i.val.val,l)).ne' ?_
  rw [mul_assoc,hx,← d.weight,hy,value_discount]
  have he := d.form (boost t.a⁻¹ (value F.cost F.period_pos y u.width))
    (i.val.val,l) i.val.property.1
  rw [t.recover] at he
  rw [he,inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ (zero_lt_one.trans_le t.one).ne')]

open scoped Classical in
def flow (u v : ℝ) (x : Map F.Tone) : (Fin r → ℝ) →L[ℝ] Map F.Tone :=
  if h : (0 ≤ u ∧ u ≤ 1) ∧ u < v then
    F.emit r ⟨u,h.1⟩ h.2 (d.symbol.map (F.put t.sheet u x)) else 0

theorem flow_eq (u : Wide) {v : ℝ} (h : u.val < v) (x : Map F.Tone) :
    d.flow u.val v x = F.emit r u h (d.symbol.map (F.put t.sheet u.width x)) :=
  dite_eq_left (⟨u.property,h⟩ : (0 ≤ u.val ∧ u.val ≤ 1) ∧ u.val < v)

theorem radius : ∃ ρ > (0 : ℝ), ∀ (u : Wide) (v : ℝ) (h : u.val < v) (x : Map F.Tone),
    x ∈ Metric.ball (F.slice t.sheet u.width) ρ → ∀ g,
      t.down (d.flow u.val v x g) =
        F.emit r u h (S.map (F.put o u.width (t.down x))) g := by
  obtain ⟨ρ,hρ,he⟩ := Metric.eventually_nhds_iff_ball.mp d.along
  refine ⟨ρ,hρ,fun u v h x hx g => ?_⟩
  have hy : F.put t.sheet u.width x ∈ Metric.ball t.sheet ρ := by
    rw [mem_ball_iff_norm] at hx ⊢
    exact (F.put_distance t.sheet _ x).trans_lt hx
  ext i
  rw [down_apply,d.flow_eq u h,F.emit_apply,F.emit_apply,← t.down_put,Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_left_comm,mul_left_comm ((t.a⁻¹)^_),he _ hy]

end Reading

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Gain
end
