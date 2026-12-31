module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Tilt.Error
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Insert.Station
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Use the same finite grid in the two laws. The word and its
projection belong to the original realization, while its
approximation error is measured after tilting. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Tilt

open scoped Topology
open Critical Filter MeasureTheory Real Set UniqueCFT.Modular
open Planar.Recovery.Plane (space future)
open Planar.Recovery.Strong.Magnetic (info)
open Fan (cap total capCost height mass height_pos stations angle rotated factors factors_action)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q P : FieldLaw 2} {J : space Q →ₗᵢ[ℂ] H}
    {M : VonNeumannAlgebra H} {Ω : H} {h : Cyclic M Ω} {h' : Cyclic M.commutant Ω}
    {ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure}
    {x y : Lp ℝ 2 Q.toMeasure} {v : Field 2 → ℝ}
    {he : MemLp (fun w => exp (y w)) 2 Q.toMeasure}
    {N : ℕ} {s σ k l τ : ℝ} {Y : Fin N → Lp ℝ 2 Q.toMeasure}

def gridValue (ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure)
    (hl : 0 ≤ l) (s : ℝ) (Y : Fin N → Lp ℝ 2 Q.toMeasure) :=
  Fan.total (fun i => Fan.cap hl (rotated ht s Y i))

theorem grid_future (hN : 0 < N) (hY : ∀ i, RayAction M J (Y i)) (hl : 0 ≤ l)
    (hs : 0 < s) (hs' : s ≤ 1) :
    AEStronglyMeasurable[info future] (⇑(gridValue ht hl s Y)) Q.toMeasure := by
  have hA := factors_action hN l hY
  have hg (m : List (ℝ × Fin N)) (hm : ∀ p ∈ m, p.1 ∈ Ico 0 π) :
      AEStronglyMeasurable[info future] (angleProduct (factors l Y) m) Q.toMeasure := by
    induction m with
    | nil => exact aestronglyMeasurable_const
    | cons p m ih =>
      exact (Polar.trace_inside (hA p.2) (hm p (List.mem_cons_self ..))).mul
        (ih fun q hq => hm q (List.mem_cons_of_mem _ hq))
  have hf := hg (stations N s) (List.forall_mem_ofFn_iff.mpr fun i =>
    ⟨(Fan.angle_mem hs hs' i).1,max_lt (by linarith only [hs',pi_gt_three]) (Stack.node_lt i.isLt)⟩)
  have hw : AEStronglyMeasurable[info future] (fun w => exp (gridValue ht hl s Y w)) Q.toMeasure :=
    hf.congr (Fan.product_ae ht hl s Y)
  obtain ⟨g,hg,hg'⟩ := hw
  refine ⟨fun w => log (g w),hg.measurable.log.stronglyMeasurable,?_⟩
  filter_upwards [hg'] with w he using by rw [← he,log_exp]

theorem grid_mem (hN : 0 < N) (hY : ∀ i, RayAction M J (Y i)) (hl : 0 ≤ l)
    (s : ℝ) (he : MemLp (fun w => exp (y w)) 2 Q.toMeasure) :
    MemLp (fun w => exp (y w) * exp (gridValue ht hl s Y w)) 2 Q.toMeasure := by
  have hb := Insert.abs_product (factors_action hN l hY) (stations N s)
  refine (he.mul_const (exp (π*l))).of_le
    (he.aestronglyMeasurable.mul (continuous_exp.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable _))) ?_
  filter_upwards [Fan.product_ae ht hl s Y] with w hw
  have hi := hb w
  rw [Fan.price hN,hw] at hi
  rw [norm_mul,norm_mul,Real.norm_eq_abs (exp (π*l)),abs_exp]
  exact mul_le_mul_of_nonneg_left hi (norm_nonneg _)

omit [CompleteSpace H] in
theorem grid_ae (h : Law J P y) (hl : 0 ≤ l)
    {U : Fin N → Lp ℝ 2 P.toMeasure}
    (hu : ∀ i, ⇑(U i) =ᵐ[P.toMeasure] ⇑(rotated ht s Y i)) :
    ⇑(Fan.total (fun i => Fan.cap hl (U i))) =ᵐ[P.toMeasure] ⇑(gridValue ht hl s Y) := by
  have hm (i) : ⇑(Fan.cap hl (U i)) =ᵐ[P.toMeasure] ⇑(Fan.cap hl (rotated ht s Y i)) :=
    (Fan.cap_ae hl _).trans (((hu i).fun_comp (fun t => min t l)).trans
      ((Fan.cap_ae hl (rotated ht s Y i)).filter_mono h.ac.ae_le).symm)
  filter_upwards [Fan.total_ae (fun i => Fan.cap hl (U i)),
    h.ac.ae_le (Fan.total_ae (fun i => Fan.cap hl (rotated ht s Y i))),ae_all_iff.mpr hm]
    with w h₁ h₂ h₃
  rw [gridValue,h₁,h₂]
  exact congrArg (_ * ·) (Finset.sum_congr rfl fun i _ => h₃ i)

def Grid (M : VonNeumannAlgebra H) (J : space Q →ₗᵢ[ℂ] H) (P : FieldLaw 2)
    (ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure)
    (s σ : ℝ) (v : Field 2 → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (Y : Fin N → Lp ℝ 2 Q.toMeasure)
    (U : Fin N → Lp ℝ 2 P.toMeasure) (V : Lp ℝ 2 P.toMeasure),
    0 < N ∧ (∀ i, RayAction M J (Y i)) ∧ (∀ i, ⇑(U i) =ᵐ[P.toMeasure] ⇑(rotated ht s Y i)) ∧
    (∀ i, Tame P.toMeasure rate σ (U i)) ∧ ⇑V =ᵐ[P.toMeasure] v ∧ ‖V-Fan.total U‖ ≤ ε

theorem Grid.prepare (g : Grid M J P ht s σ v)
    (hL : Law J P y) (hy : J (expVector he) ≠ 0)
    {b : ℕ → ℝ} {B : ℕ → Field 2 → ℝ}
    (hB : ∀ n, TraceAction M J (b n) (B n))
    (hτ : 0 < τ) (hb : ∀ n, Tame Q.toMeasure rate τ (Dyson.reading (hB n)))
    (hx : Tendsto (fun n => Dyson.reading (hB n)) atTop (𝓝 x)) (hr : Dyson.sweep ht x = y)
    (hΩ : J (Planar.Recovery.Plane.vacuum Q) = Ω)
    (hg : AngleReach J (standard h h') ht) (hs : 0 < s) (hs' : s ≤ 1)
    (hσ : 0 < σ) (hk : 1 ≤ k) (hv : MemLp (fun w => exp (y w)*exp (v w)) 2 Q.toMeasure)
    (hf : AEStronglyMeasurable[info future] v Q.toMeasure) (htv : Tame P.toMeasure rate σ v) :
    ∃ A ∈ M.commutant, ‖A‖ ≤ Fan.budget s (height σ k) k ∧
      ‖wave J he hv - A (NormedSpace.normalize (J (expVector he)))‖ ≤ (capCost+2)/k := by
  obtain ⟨n,Y,U,V,hn,hY,hu,htU,hV,ha⟩ := g _ (exp_pos (mass σ - height σ k))
  have hl := (height_pos hσ hk).le
  have hk' := zero_lt_one.trans_le hk
  let d := gridValue ht hl s Y
  have hd := grid_mem (ht := ht) hn hY hl s he
  have hd' : MemLp (fun w => exp (y w + d w)) 2 Q.toMeasure :=
    hd.ae_eq (.of_forall fun w => (exp_add _ _).symm)
  obtain ⟨A,hA,h₁,h₂⟩ := Insert.station hB hτ hb hx hr he hy hΩ hg hn hY hs hs' hl hk' hd'
  have he' : expVector hd' = Planar.Recovery.Plane.project Q (lift hd) := by
    refine congrArg (Planar.Recovery.Plane.project Q) (Lp.ext ?_)
    filter_upwards [lift_ae hd',lift_ae hd] with w hw hw'
    rw [hw,hw',exp_add]
  change ‖‖J (expVector he)‖⁻¹ • J (expVector hd') - A (NormedSpace.normalize (J (expVector he)))‖ ≤ 2/k at h₂
  rw [he'] at h₂
  refine ⟨A,hA,h₁,(norm_sub_le_norm_sub_add_norm_sub _ (wave J he hd) _).trans ?_⟩
  rw [add_div]
  refine add_le_add (le_of_sq_le_sq ?_ (div_pos Fan.capCost_pos hk').le) h₂
  obtain ⟨hi,hb'⟩ := capped hn hσ hk hl htU (htv.congr hV.symm) ha
  have hh : (fun w => (exp (v w) - exp (d w))^2) =ᵐ[P.toMeasure]
      fun w => (exp (V w) - exp (Fan.total (fun i => Fan.cap hl (U i)) w))^2 := by
    filter_upwards [hV,grid_ae hL hl hu] with w hh h₃
    rw [hh,h₃]
  exact (compare hL hy hv hd hf (grid_future hn hY hl hs hs')
    (hi.congr hh.symm)).trans ((integral_congr_ae hh).trans_le hb')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Tilt
end
