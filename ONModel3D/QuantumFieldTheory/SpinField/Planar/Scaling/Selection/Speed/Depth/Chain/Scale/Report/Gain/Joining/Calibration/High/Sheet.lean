module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Base

/-! A high-band bound on the original diagrams gives an ordinary
bounded magnetic sheet after reweighting each marked item. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High

open Network Network.Flow MeasureTheory
open Critical.Interaction (Kernel)
open Mobius.Table (Kit Sound)

variable {A B C b a Δ : ℝ} {κ : Type} [Fintype κ] {K : Kernel 2} {k : Kit κ}

def Paid (K : Kernel 2) (Δ : ℝ) (k : Kit κ) (A B C a : ℝ) : Prop :=
  ∀ w : Family, Legal A B w.2 →
    |weight a (plot K Δ k B) w| ≤ C^w.1 * markPrice B^(count w.2)

variable (h : Sound K Δ k A B) (hC : 0 < C) (hp : Paid K Δ k A B C a)

include h hC hp in
theorem priced {w : Family} (hw : Legal A B w.2) {u : ℝ} (hu : 0 ≤ u) :
    |weight a (plot K Δ k B) w| ≤ load B C u w := by
  have := markPrice_pos h.pos
  exact (hp w hw).trans (le_mul_of_one_le_right (by positivity)
    (Real.one_le_exp (mul_nonneg hu (zero_le_one.trans (expense_nonneg B w.2)))))

theorem measurable_marks (a : ℝ) : Measurable fun w : Family => a^count w.2 :=
  measurable_family fun _ => (measurable_from_nat (f := fun m : ℕ => a^m)).comp measurable_count

def sheet (b : ℝ) (h : Sound K Δ k A B) (hC : 0 < C) (hp : Paid K Δ k A B C a) :
    Sheet A B b :=
  Table.ofBound (fun q => weight a (plot K Δ k B) q.2.val / load B C (max 0 q.1.val) q.2.val)
    ((((measurable_marks a).comp (measurable_subtypeVal.comp measurable_snd)).mul
      ((measurable_plot h).comp
        ((measurable_subtypeVal.comp measurable_snd).subtype_mk (p := fun w : Family => Legal A B w.2)
          (h := fun q => q.2.property.1)))).div ((measurable_load B C).comp
          ((measurable_const.max (Width.measurable_val.comp measurable_fst)).prodMk
            (measurable_subtypeVal.comp measurable_snd)))) 1 fun q => by
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (load_pos h.pos hC _ _),
      div_le_one (load_pos h.pos hC _ _)]
    exact priced h hC hp q.2.property.1 (le_max_left _ _)

include h hC hp

theorem sheet_apply (w : Index A B b) {u : Width} (hu : 0 ≤ u.val) :
    sheet b h hC hp (u,w) = weight a (plot K Δ k B) w.val / load B C u.val w.val := by
  change weight a (plot K Δ k B) w.val / load B C (max 0 u.val) w.val = _
  rw [max_eq_right hu]

theorem steady (hb : 1 < b) (h₀ : Mobius.Table.value K 1 = 1) :
    Steady C (zero_lt_one.trans hb) (sheet b h hC hp) (weight a (Flow.reference K Δ k A B)) := by
  intro u
  funext w
  unfold value weight
  split_ifs with hw
  · have he : IsEmpty (Fin w.1) := by rw [hw]; exact Fin.isEmpty'
    rw [reference_empty h₀ hw,count,Finset.sum_of_isEmpty,pow_zero,one_mul]
  let r := step b (zero_lt_one.trans hb) (-period B b w)
  let y := shrink B b (zero_lt_one.trans hb) w
  have hy : Legal A B y.2 ↔ Legal A B w.2 := legal_scale r w.2
  by_cases hl : Legal A B w.2
  · let t : Index A B b := ⟨y,hy.mpr hl,shrink_breadth h.large hb hw⟩
    rw [out_apply (sheet b h hC hp) u.width t,sheet_apply h hC hp t (u := u.width) u.nonneg,
      weight,reference_eq hl]
    have h₁ : plot K Δ k B t.val = plot K Δ k B w := plot_scale h r hl
    have h₂ : load B C u.width.val t.val = load B C u.width.val w := load_scale B C _ w r
    have h₃ : count t.val.2 = count w.2 := count_scale _ _
    rw [h₁,h₂,h₃,mul_div_cancel₀ _ (load_pos h.pos hC _ _).ne']
  · have he : ¬∃ v : Width × Index A B b, Prod.map id Subtype.val v = (u.width,y) := by
      rintro ⟨⟨v,z⟩,hz⟩
      have hz' : z.val = y := congrArg Prod.snd hz
      exact hl (hy.mp (hz' ▸ z.property.1))
    rw [out,Function.extend_apply' _ _ _ he,Flow.reference,ite_eq_right hl,mul_zero]
    exact mul_zero _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High
end
