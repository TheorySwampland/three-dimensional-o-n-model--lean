module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Strip.Growth
public import NonzeroQFT.AngularPeriod
public import NonzeroQFT.AngularRigidity

/-! A quarter turn is a real period. Each local estimate has the same type strictly below four, so the glued holomorphic function is constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Strip

open Filter Set Metric NonzeroQFT
open ConstructiveQFT.Model.Ising3D.ScalingLimit (angularVerticalStrip)
open Critical.Rotation (window pane)
open scoped Topology
variable {p : ℝ → ℂ} {w b D s : ℝ} {F : ℕ → ℂ → ℂ}

open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (mem_angularVerticalStrip periodic_of_real_periodic exists_entire_of_vertical_strips
    entire_eq_of_periodic_of_polynomial_exponential_bound)
variable {a : ℝ}

theorem At.shift {p q : ℝ → ℂ} {t : ℝ} (hp : At a p 0)
    (he : ∀ s, p (s-t) = q s) : At a q t := by
  obtain ⟨r,C,F,hr,hC,hF,hp,hb⟩ := hp
  have ht : MapsTo (fun z : ℂ => z - t) (angularVerticalStrip t r)
      (angularVerticalStrip 0 r) := by
    intro z hz
    simpa only [mem_angularVerticalStrip,Complex.sub_re,Complex.ofReal_re,sub_zero] using hz
  refine ⟨r,C,fun z => F (z-t),hr,hC,
    hF.comp (differentiable_id.sub_const _).differentiableOn ht,?_,?_⟩
  · intro s hs
    change F ((s:ℂ) - t) = q s
    rw [← Complex.ofReal_sub,hp _ (by simpa only [sub_zero] using hs),he]
  · intro z hz
    simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using hb _ (ht hz)

theorem At.reverse {p q : ℝ → ℂ} {t : ℝ} (hp : At a p (-t))
    (he : ∀ s, p (-s) = q s) : At a q t := by
  obtain ⟨r,C,F,hr,hC,hF,hp,hb⟩ := hp
  have ht : MapsTo (fun z : ℂ => -z) (angularVerticalStrip t r) (angularVerticalStrip (-t) r) := by
    intro z hz
    change |(-z).re - -t| < r
    rw [Complex.neg_re,show -z.re - -t = -(z.re-t) by ring,abs_neg]
    exact hz
  refine ⟨r,C,fun z => F (-z),hr,hC,hF.comp differentiable_id.neg.differentiableOn ht,?_,?_⟩
  · intro s hs
    have hv : |-s - -t| < r := by rwa [show -s - -t = -(s-t) by ring,abs_neg]
    change F (-(s:ℂ)) = q s
    rw [← Complex.ofReal_neg,hp _ hv,he]
  · intro z hz
    simpa only [Complex.neg_im,abs_neg] using hb _ (ht hz)


theorem uniform_bound {G : ℂ → ℂ} {T : ℝ}
    (hT : 0 < T) (hp : Function.Periodic G (T : ℂ))
    (hlocal : ∀ t : ℝ, ∃ r > 0, ∃ C ≥ 0, ∀ z : ℂ, |z.re - t| < r →
      ‖G z‖ ≤ C * growth a |z.im|) :
    ∃ C ≥ 0, ∀ z : ℂ, ‖G z‖ ≤ C * growth a |z.im| := by
  classical
  choose r hr C hC hbound using hlocal
  have hcover : Set.Icc 0 T ⊆ ⋃ t : ℝ, Metric.ball t (r t) := fun x _ =>
    Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hr x)⟩
  obtain ⟨s, hs⟩ := isCompact_Icc.elim_finite_subcover (fun t => Metric.ball t (r t))
    (fun _ => Metric.isOpen_ball) hcover
  refine ⟨∑ t ∈ s, C t, Finset.sum_nonneg (fun t _ => hC t), fun z => ?_⟩
  let k := ⌊z.re / T⌋
  let w := z - ((k : ℝ) * T : ℝ)
  have hwre : w.re = z.re - (k : ℝ) * T := by simp [w]
  have hwim : w.im = z.im := by simp [w]
  have hwG : G w = G z := by simpa [w] using hp.sub_int_mul_eq (x := z) k
  have hw : w.re ∈ Set.Icc 0 T := by
    rw [hwre]
    exact ⟨Int.sub_floor_div_mul_nonneg _ hT, (Int.sub_floor_div_mul_lt _ hT).le⟩
  obtain ⟨t, ht, hwt⟩ := Set.mem_iUnion₂.mp (hs hw)
  have hc : C t ≤ ∑ a ∈ s, C a := Finset.single_le_sum (fun a _ => hC a) ht
  calc
    ‖G z‖ = ‖G w‖ := congrArg norm hwG.symm
    _ ≤ C t * growth a |w.im| :=
      hbound t w (by simpa only [Metric.mem_ball, Real.dist_eq] using hwt)
    _ ≤ _ := by rw [hwim]; exact mul_le_mul_of_nonneg_right hc (by unfold growth; positivity)


theorem constant (hp : Function.Periodic p (Real.pi/2)) (ha : a < 4)
    (ht : ∀ t, At a p t) (x : ℝ) : p x = p 0 := by
  choose r C F hr hC hd he hb using ht
  obtain ⟨G,hG,hGF,hp'⟩ := exists_entire_of_vertical_strips p r hr F hd he
  have hper : Function.Periodic (fun t : ℝ => G (t:ℂ)) (Real.pi/2) :=
    fun t => (hp' _).trans ((hp t).trans (hp' _).symm)
  have hh := periodic_of_real_periodic
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr hG) hper
  have hπ : 0 < Real.pi/2 := by positivity
  obtain ⟨D,hD,hb'⟩ := uniform_bound (a := a) hπ hh fun t =>
    ⟨r t,hr t,C t,hC t,fun z hz => by rw [hGF t hz]; exact hb t z hz⟩
  have ha' : a < 2*Real.pi/(Real.pi/2) := by
    rwa [show 2*Real.pi/(Real.pi/2) = 4 by field_simp; ring]
  rw [← hp',← hp',Complex.ofReal_zero]
  exact entire_eq_of_periodic_of_polynomial_exponential_bound 4 hπ ha' hD hG hh
    (fun z => by rw [mul_assoc]; exact hb' z) x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Strip
end
