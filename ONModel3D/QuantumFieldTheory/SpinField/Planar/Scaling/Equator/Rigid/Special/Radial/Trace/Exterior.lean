module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Trace.Current
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! Pointwise locality from smeared locality for a continuous
commutator. The open set need only lie in the allowed region
for the stated family of tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Trace

open Filter Set UniqueCFT.Geometry.Wedge
open scoped Topology InnerProductSpace


variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {R : ℝ × ℂ → Motion H} {p : ℝ → H →L[ℂ] H} {κ : Type*}

open MeasureTheory
open scoped ContDiff
variable [CompleteSpace H]
variable (g : Germ R p (Fin 3)) (hR : Shift R)
    (hT : ∀ a, 0 ≤ a → ∀ x v, p a (R x v) = R x (p a v))
    (hc : Clock (time R) p)
    (hsym : ∀ a, 0 < a → ∀ v w, ⟪p a v,w⟫_ℂ = ⟪v,p a w⟫_ℂ)
    {z v : H}

variable {N : VonNeumannAlgebra H} {X : H →L[ℂ] H}
local notation "Φ" => g.heated hR hT


theorem vanishes {w : Passage.Current} (hc : ∀ k, Continuous (w k))
    {D : Set (ℝ × ℂ)} (ho : IsOpen D)
    (h : ∀ f : Fin 3 → Test, (∀ k x, (f k).toFun x ≠ 0 → x ∈ D) → Passage.test f w = 0)
    (k : Fin 3) {x : ℝ × ℂ} (hx : x ∈ D) : w k x = 0 := by
  have ha : w k =ᵐ[(volume : Measure (ℝ × ℂ)).restrict D] fun _ => 0 := by
    rw [Filter.EventuallyEq,ae_restrict_iff' ho.measurableSet]
    refine ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hc k).continuousOn.locallyIntegrableOn ho.measurableSet) ?_
    intro f hf hF hs
    let b : Fin 3 → Test := fun j => if j = k then ⟨f,hf,hF⟩ else 0
    have he (j : Fin 3) (x) : (b j).toFun x = if j = k then f x else 0 := by
      by_cases hj : j = k
      · simp [b,hj]
      simp only [b,ite_eq_right hj]
      rfl
    have hz : Passage.test b w = 0 := h b (by
      intro j y hy
      rw [he] at hy
      split at hy
      · exact hs (subset_tsupport f hy)
      exact False.elim (hy rfl))
    rw [← hz]
    refine integral_congr_ae (.of_forall fun y => ?_)
    change f y • w k y = ∑ j, ((b j).toFun y : ℂ) * w j y
    rw [Finset.sum_eq_single k]
    · rw [he,ite_eq_left rfl,← Complex.coe_smul,smul_eq_mul]
    · intro j _ hj
      rw [he,ite_eq_right hj,Complex.ofReal_zero,zero_mul]
    simp
  exact Measure.eqOn_open_of_ae_eq ha ho (hc k).continuousOn continuousOn_const hx

variable {net : Set ℂ → VonNeumannAlgebra H}
    {A B : ℝ → VonNeumannAlgebra H} {Ω : H} {q r : ℝ}

include hR hT hc hsym

theorem away (hg : g.Local net) (hreal : g.Real)
    (hz : z ∈ orbit (time R)) (hv : v ∈ orbit (time R)) (hX : X ∈ smooth (time R) N)
    {D : Set (ℝ × ℂ)} (ho : IsOpen D) (hq : 0 < q)
    (h : ∀ x ∈ D, ∃ S : Set ℂ, IsOpen S ∧ (∀ y ∈ S, q ≤ ‖y‖) ∧
      (R (-x)).conjStarAlgEquiv X ∈ net S)
    (k : Fin 3) {x : ℝ × ℂ} (hx : x ∈ D) : current g z X v k x = 0 := by
  apply vanishes (continuous_current g hR hT hc hsym hz hv hX) ho _ k hx
  intro f hf
  have ha : Away R net q f X := fun j y hy => h y (hf j y hy)
  have he := field_away g hR hT hc hg hreal hsym hq ha
    (fun _ h => smooth_orbit hX h) (fun _ h => smooth_orbit (smooth_adjoint hX) h) ⟨v,hv⟩
  rw [tested g hR hT hc hsym hz hv hX,ContinuousLinearMap.adjoint_inner_left,sub_eq_zero]
  exact congrArg (inner ℂ z) he

theorem far (hg : g.Local net) (hreal : g.Real) (hO : Regions R net Ω A B)
    (hz : z ∈ orbit (time R)) (hv : v ∈ orbit (time R)) (hX : X ∈ smooth (time R) (A r))
    (hr : 0 < r) (hq : r ≤ q) (k : Fin 3) (x : ℝ × ℂ)
    (hx : 4*q ≤ ‖x.2‖) (ht : |x.1| ≤ q/4) : current g z X v k x = 0 := by
  have hu : Group (time R) := ⟨hR.zero,fun s t => by
    simpa [time] using hR.add (s,0) (t,0)⟩
  have hq' := hr.trans_le hq
  let D : Set (ℝ × ℂ) := {y | 4*q < ‖y.2‖ ∧ |y.1| < q/4}
  have ho : IsOpen D := (isOpen_lt continuous_const continuous_snd.norm).inter
    (isOpen_lt continuous_fst.abs continuous_const)
  have he (y) (hy : y ∈ D) : current g z X v k y = 0 :=
    away g hR hT hc hsym hg hreal hz hv hX ho hq' (fun t ht =>
      hO.inner r hr t q hq ht.1.le ht.2.le X (hu.mem_of_smooth hX)) k hy
  let f : ℝ → ℝ × ℂ := fun s => ((1-s)*x.1,(1+s) • x.2)
  have hf : Continuous f := ((continuous_const.sub continuous_id).mul continuous_const).prodMk
    ((continuous_const.add continuous_id).smul continuous_const)
  have hl := ((continuous_current g hR hT hc hsym hz hv hX k).comp hf).tendsto 0
  simp only [Function.comp_apply,show f 0 = x by simp [f]] at hl
  refine tendsto_nhds_unique (hl.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0))
    ((tendsto_const_nhds (x := (0:ℂ))).congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with s hs
  refine (he (f s) ?_).symm
  change 4*q < ‖(1+s) • x.2‖ ∧ |(1-s)*x.1| < q/4
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith [hs.1] : 0 < 1+s),
    abs_mul,abs_of_pos (by linarith [hs.2] : 0 < 1-s)]
  exact ⟨hx.trans_lt (lt_mul_of_one_lt_left (by linarith) (by linarith [hs.1])),
    (mul_le_mul_of_nonneg_left ht (by linarith [hs.2])).trans_lt
      (mul_lt_of_lt_one_left (by positivity) (by linarith [hs.1]))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Trace
end
