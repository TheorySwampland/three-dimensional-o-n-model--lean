module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Core
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Analytic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Active.Uniform
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Bound

/-! A charge is analytic in moving external coordinates when the support
of the test gradient avoids the insertions. The generator and the
cutoff remain fixed, so the weights require only continuity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Magnetic

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology InnerProductSpace ContDiff

open Construction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ → ℕ}
  {ι : Type} {Y : ι → PointSource n} {H : PointSource.Collection ι}
  {m : ℕ} {V : Point 2 → Point 2} {g : Point 2 → ℝ}

theorem analytic_cons {F : ℝ → Config 2 m} {t : ℝ} (p : Point 2) (hF : AnalyticAt ℝ F t) :
    AnalyticAt ℝ (fun s => (Fin.cons p (F s) : Config 2 (m+1))) t :=
  (Compact.Active.join_analytic (p,F t)).comp
    (f := fun s => (p,F s)) (analyticAt_const.prod hF)

theorem analytic_response (hj : PointSource.Joint ν Y H) (l : Fin m → ι)
    {F : ℝ → Config 2 m} {t : ℝ} (hF : AnalyticAt ℝ F t) {p : Point 2}
    (hsep : Function.Injective (Fin.cons p (F t)))
    (V : Point 2 → Point 2) (τ : Fin 3 × Fin 3 → ι) (a : ι) (d : ℝ) (C : Tensor) :
    AnalyticAt ℝ (fun s => response H τ a l p (F s) V d C) t := by
  have ha (b : ι) := hj.analytic (Fin.cons b l) hsep
  have hh := analytic_cons p hF
  let e : Config 2 (m+1) := Pi.single 0 (V p)
  have hd := ((ContinuousLinearMap.apply ℝ ℝ (e : Config 2 (m+1))).analyticAt _).comp
    (ha a).fderiv
  unfold response
  let J := fun s => (Fin.cons p (F s) : Config 2 (m+1))
  have hb (b : ι) := (ha b).comp (f := J) (x := t) hh
  refine ((hd.comp (f := J) (x := t) hh).add
    ((analyticAt_const (v := d)).mul (hb a))).add ?_
  exact Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ =>
    (analyticAt_const (v := C i j / 2)).mul (hb (τ (i,j)))

private theorem separated_near {F : ℝ → Config 2 m} {t : ℝ} {K : Set (Point 2)}
    (hF : AnalyticAt ℝ F t) (hK : IsCompact K)
    (hsep : ∀ x ∈ K, Function.Injective (Fin.cons x (F t))) :
    ∀ᶠ s in 𝓝 t, ∀ x ∈ K, Function.Injective (Fin.cons x (F s)) := by
  by_cases h : K.Nonempty
  · obtain ⟨x,hx⟩ := h
    have hi : ∀ᶠ s in 𝓝 t, Function.Injective (F s) :=
      hF.continuousAt.tendsto.eventually
        (eventually_mem_set.mpr ((isOpen_injective_config m).mem_nhds
          (Fin.cons_injective_iff.mp (hsep x hx)).2))
    have he : ∀ᶠ s in 𝓝 t, ∀ j, F s j ∉ K := by
      refine eventually_all.mpr fun j => ?_
      have hn : F t j ∉ K := fun hf =>
        (Fin.cons_injective_iff.mp (hsep _ hf)).1 ⟨j,rfl⟩
      exact (tendsto_pi_nhds.mp hF.continuousAt.tendsto j).eventually
        (eventually_mem_set.mpr (hK.isClosed.isOpen_compl.mem_nhds hn))
    filter_upwards [hi,he] with s hi he x hx
    refine Fin.cons_injective_iff.mpr ⟨?_,hi⟩
    rintro ⟨j,rfl⟩
    exact he j hx
  · exact Eventually.of_forall fun _ x hx => (h ⟨x,hx⟩).elim

theorem analytic_charge (hj : PointSource.Joint ν Y H) (l : Fin m → ι)
    {F : ℝ → Config 2 m} {t : ℝ} (hF : AnalyticAt ℝ F t)
    (hsep : ∀ x ∈ tsupport (fderiv ℝ g), Function.Injective (Fin.cons x (F t)))
    (hV : ContDiff ℝ ∞ V) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (τ : Fin 3 × Fin 3 → ι) :
    AnalyticAt ℝ (fun s => charge H τ l (F s) V g) t := by
  let K := tsupport (fderiv ℝ g)
  have hK : IsCompact K :=
    hc.isCompact.of_isClosed_subset (isClosed_tsupport _) (tsupport_fderiv_subset ℝ)
  let w (k : Fin 3 × Fin 3) (x : Point 2) := weight V g x k.1 k.2 / 2
  have hw (k : Fin 3 × Fin 3) : Continuous (w k) := by
    have hg' : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by simp)
    exact ((hg'.clm_apply (continuous_const (y := axis k.1))).mul
      ((continuous_apply k.2).comp hV.continuous)).div_const 2
  let Q (k : Fin 3 × Fin 3) (z : ℝ × Point 2) :=
    H (m+1) (Fin.cons (τ k) l) (Fin.cons z.2 (F z.1))
  have ha (k : Fin 3 × Fin 3) (x) (hx : x ∈ K) : AnalyticAt ℝ (Q k) (t,x) := by
    have he : AnalyticAt ℝ (fun z : ℝ × Point 2 => (z.2,F z.1)) (t,x) :=
      ((ContinuousLinearMap.snd ℝ ℝ (Point 2)).analyticAt _).prod
        (hF.comp ((ContinuousLinearMap.fst ℝ ℝ (Point 2)).analyticAt (t,x)))
    exact (hj.analytic (Fin.cons (τ k) l) (hsep x hx)).comp
      (f := fun z : ℝ × Point 2 => (Fin.cons z.2 (F z.1) : Config 2 (m+1))) (x := (t,x))
      ((Compact.Active.join_analytic (x,F t)).comp
        (f := fun z : ℝ × Point 2 => (z.2,F z.1)) (x := (t,x)) he)
  have hr := Finset.analyticAt_fun_sum (Finset.univ : Finset (Fin 3 × Fin 3))
    (fun k _ => Visitor.analytic_integral_compact (μ := volume) hK (ha k) (hw k))
  apply hr.congr
  filter_upwards [separated_near hF hK hsep] with s hs
  unfold charge
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) (μ := volume)
    (f := fun x => T H τ l (F s) (weight V g x) x) (fun x hx => by
      have hz : fderiv ℝ g x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds
      simp [T, weight, hz])]
  rw [← integral_finsetSum]
  · refine setIntegral_congr_fun hK.measurableSet fun x _ => ?_
    simp only [Fintype.sum_prod_type, w, Q, T]
  · intro k _
    apply ContinuousOn.integrableOn_compact hK
    refine (hw k).continuousOn.mul ?_
    intro x hx
    have hc' : Continuous (fun x : Point 2 => (Fin.cons x (F s) : Config 2 (m+1))) := by
      refine continuous_pi fun i => ?_
      cases i using Fin.cases
      · exact continuous_id
      · exact continuous_const
    exact ((hj.analytic (Fin.cons (τ k) l) (hs x hx)).continuousAt.comp
      (f := fun a : Point 2 => (Fin.cons a (F s) : Config 2 (m+1))) (x := x)
      hc'.continuousAt).continuousWithinAt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Magnetic
end
