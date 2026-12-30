module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Slit.Fee.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Slit.Fee.Tube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Slit.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Rim.Local
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One slit width suffices on an entire thermal row, once the
information of the unmeasured thin column tends to zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Slit

open Set Filter Real
open Equator.Arm.Slot (D)
open Equator.Arm.Buffer (cap price)
open Equator.Loop.Time.Lower.Slit (Curve seam keep)
open scoped Topology

variable {U : Ultrafilter ℕ}

private theorem straight_prior_zero (r a : ℝ) : Equator.Arm.Opening.prior r a 0 = Equator.Arm.Opening.ends r a := by
  have h : Equator.Arm.Slot.keep r 0 = D r := by
    ext z
    simp only [Equator.Arm.Slot.keep,Equator.Arm.Slot.K,Equator.Arm.Slot.L,mem_union,mem_inter_iff,mem_ofPred_eq,zero_mul,neg_zero]
    exact ⟨fun he => he.elim And.left And.left,fun he =>
      (le_total z.re 0).elim (fun hh => Or.inl ⟨he,hh⟩) fun hh => Or.inr ⟨he,hh⟩⟩
  rw [Equator.Arm.Opening.prior,h]
  exact inter_eq_self_of_subset_right inter_subset_left

private theorem eventual_price {R : ℕ → ℝ} {η : ℝ} {rows : ℕ → Length.Band}
    (h : Drift.Input)
    (f : Curve) (hR : Tendsto R U atTop) (hn : Narrow rows f U R) (hη : 0 < η) :
    ∃ e : ℝ, 0 < e ∧ e < 1/2 ∧ ∀ᶠ i in U,
      price (entropy (rows i)) (seam f (R i) e) (keep f (R i) e) (cap (R i) (1/2)) ≤ η := by
  have hα : 0 < (1/64 : ℝ) := by norm_num
  obtain ⟨C₀,d,a⟩ := h.panels
  obtain ⟨p₀,C,hp₀,_,hc⟩ :=
    Rim.Series.contact h.block h.amplitude a hα (by norm_num)
  obtain ⟨p,⟨hp,hp'⟩,hpη⟩ := Equator.Contact.Ends.choose hp₀ hα (by positivity : 0 < η/4) C
  let l : ℝ := 1/2
  have hl : 0 < l := by norm_num [l]
  let s := min (1/65536) (min (l/1024) (p*l))
  have hs : 0 < s := by unfold s; positivity
  have hs' : s ≤ 1/65536 := min_le_left ..
  have h₁ : s ≤ l/1024 := (min_le_right ..).trans (min_le_left ..)
  have h₂ : s ≤ p*l := (min_le_right ..).trans (min_le_right ..)
  have ha : 0 < s^2/4 := by positivity
  have ha' : s^2/4 ≤ 1/8 := by nlinarith only [hs,hs']
  have hwidth : ∀ᶠ e in 𝓝[>] (0:ℝ), e ∈ Ioo 0 (min l (s^2/4/8)) :=
    Ioo_mem_nhdsGT (by positivity)
  obtain ⟨e,he,hgood⟩ := (hwidth.and (hn (s^2/4) ha ha' (η/4) (by positivity))).exists
  refine ⟨e,he.1,(lt_min_iff.mp he.2).1,?_⟩
  filter_upwards [hgood,hR.eventually_gt_atTop (0:ℝ)] with i hi hr
  have hEnds := Equator.Contact.Slit.bound (partition (rows i)).submod (hc (rows i)) hr hl le_rfl
    ⟨hp,hp'.trans (min_le_left ..)⟩ hs hs' h₁ h₂ 0
  rw [Equator.Arm.Opening.shoulder,straight_prior_zero] at hEnds
  have hprice := price_bound (rows i) f hr ha ha' (lt_min_iff.mp he.2).2.le hi
  linarith only [hprice,hEnds,hpη]

theorem fees {b : ℕ → Length.Band} {t : ℕ → ℝ}
    (hc : Guard.Corner) (hd : Guard.Dense) (h : Drift.Input) (hm : Sheet.Moment) (ha : Small)
    (ht : Tendsto t U atTop)
    (hz : Tendsto (fun i => exp (t i) * Thermal.m (b i)) U (𝓝 0))
    (hthin : ∀ f : Curve, ∀ r : ℝ, 0 < r → Thin b f U (fun i => exp (t i)*r)) :
    Fees b t U := by
  intro f r hr ε hε
  have hR : Tendsto (fun i => exp (t i)*r) U atTop := by
    simpa only [Function.comp_apply,mul_comm r] using (tendsto_exp_atTop.comp ht).const_mul_atTop hr
  have hz' : Tendsto (fun i => exp (t i)*r*Thermal.m (b i)) U (𝓝 0) := by
    simpa only [mul_zero,mul_left_comm r,mul_assoc] using hz.const_mul r
  exact eventual_price h f hR
    (narrow_of_thin hc hd h.block hm ha hR hz' (hthin f r hr)) hε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Slit
end
