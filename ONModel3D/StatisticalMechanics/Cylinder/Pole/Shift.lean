module

public import ONModel3D.StatisticalMechanics.Stiffness.Continuity.Response

/-! Transfer the value at zero to a small open box of momenta.
Continuity of the positive-field symbol supplies the initial value on the transverse plane.
The cost of shifting off that plane uses only the variances of two currents. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Pole

open Filter MeasureTheory Stiffness Stiffness.Continuity
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N} {F F₁ : Momentum → ℂ}

private theorem static_le_transverse (hr : IsReflectionPositiveState ν.toMeasure)
    (hT : T.adjoint = -T) (hF : HasSymbol (twist β ν T T 0 0) 0 F) (hc : Continuous F)
    {q z : ℝ} (hq : 0 < q) (hq' : q < Real.pi) (hz : 0 < z) (hz' : z < Real.pi) :
    (F 0).re ≤ (F ![0,q,z]).re := by
  have ht : Continuous fun d : ℝ => (![0,d,d] : Momentum) :=
    continuous_vector continuous_const continuous_id continuous_id
  have hl := ((Complex.continuous_re.comp (hc.comp ht)).tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have he : (![0,0,0] : Momentum) = 0 := funext (forall_three rfl rfl rfl)
  simp only [Function.comp_apply,he] at hl
  refine le_of_tendsto hl ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min hq hz)] with d ⟨hd,hd'⟩
  exact twist_transverse hr hT hF (by simp [Real.pi_pos]) hd
    (hd'.le.trans (min_le_left _ _)) hq' hd (hd'.le.trans (min_le_right _ _)) hz'

/-- The static value of a continuous diagonal twist symbol is bounded throughout a box
separated from the origin, up to a cost proportional to the thickness of the box. -/
theorem static_box (hr : IsReflectionPositiveState ν.toMeasure)
    (hT : T.adjoint = -T) (hF : HasSymbol (twist β ν T T 0 0) 0 F) (hc : Continuous F)
    (hF₁ : HasSymbol (twist β ν T T 1 1) 0 F₁)
    {t η : ℝ} (ht : 0 < t) (ht1 : 4 * t ≤ 1) (hη : η ≤ t / 4) {k : Momentum}
    (hk : k ∈ openBox ![0,3*t,2*t] ![η,4*t,3*t]) :
    (F 0).re ≤ (F k).re + 24 * η / Real.sin (t/2) ^ 2 *
      load β ν T (openBox ![0,t,t] ![t,2*t,2*t]) := by
  let V := openBox ![0,t,t] ![t,2*t,2*t]
  have hV : V.Nonempty := openBox_nonempty (forall_three ht
    (show t < 2*t by linarith) (show t < 2*t by linarith))
  have hV' (y : Momentum) (hy : y ∈ V) :
      0 < y 2 ∧ y 2 < 1 ∧ t ≤ y 0 + y 1 ∧ y 0 + y 1 ≤ 1 := by
    have h0 : 0 < y 0 ∧ y 0 < t := hy 0
    have h1 : t < y 1 ∧ y 1 < 2*t := hy 1
    have h2 : t < y 2 ∧ y 2 < 2*t := hy 2
    exact ⟨ht.trans h2.1,by linarith,by linarith,by linarith⟩
  obtain ⟨q,hq,hrate⟩ := current_rate hr hT hF hF₁ (isOpen_openBox _ _) hV hV'
  have hπ := Real.two_le_pi
  have q0 : 0 < q 0 ∧ q 0 < t := hq 0
  have q1 : t < q 1 ∧ q 1 < 2*t := hq 1
  have q2 : t < q 2 ∧ q 2 < 2*t := hq 2
  have k0 : 0 < k 0 ∧ k 0 < η := hk 0
  have k1 : 3*t < k 1 ∧ k 1 < 4*t := hk 1
  have k2 : 2*t < k 2 ∧ k 2 < 3*t := hk 2
  let p := q 0 + q 1
  have hp : t < p ∧ p < 3*t := by unfold p; constructor <;> linarith
  have hz := static_le_transverse hr hT hF hc (ht.trans hp.1) (by linarith : p < Real.pi)
    (ht.trans q2.1) (by linarith)
  have hl : (F ![0,p,q 2]).re - (F (turned p (q 2) (k 0))).re ≤
      24 * η / Real.sin (t/2) ^ 2 * load β ν T V := by
    have hpath : Continuous (turned p (q 2)) :=
      continuous_vector continuous_id (continuous_const.sub continuous_id) continuous_const
    have hlim := ((Complex.continuous_re.comp (hc.comp hpath)).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have hstart : turned p (q 2) 0 = ![0,p,q 2] := by rw [turned,sub_zero]
    simp only [Function.comp_apply,hstart] at hlim
    refine le_of_tendsto (hlim.sub_const _) ?_
    filter_upwards [Ioo_mem_nhdsGT (k0.1.trans k0.2)] with d hd
    exact hrate hη hd.1 hd.2.le k0.1 k0.2.le
  have hm : (F (turned p (q 2) (k 0))).re ≤ (F k).re := by
    have he : (![k 0,k 1,k 2] : Momentum) = k := funext (forall_three rfl rfl rfl)
    refine le_trans (twist_transverse hr hT hF (x := k 0) (q := p-k 0) (q' := k 1)
      (z := q 2) (z' := k 2) (abs_lt.mpr ⟨by linarith,by linarith⟩)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)) ?_
    rw [he]
  exact hz.trans ((sub_le_iff_le_add'.mp hl).trans (add_le_add_left hm _))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Pole
end
