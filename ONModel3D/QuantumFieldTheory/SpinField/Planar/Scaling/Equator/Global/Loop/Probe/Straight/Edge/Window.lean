module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Edge.Variation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Edge.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Leakage.Arc.Integral

/-! Two radial paths starting at the same disk. The common reference
cost cancels before the absolute estimates are integrated. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Edge

open Filter Set MeasureTheory Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner
open UniqueCFT.Entropy.Sweep.Inner.Polygon
open UniqueCFT.Geometry.Polygon
open Window.Pulse

variable {S : Finset Sweep.Site → ℝ} {n : ℕ} {M w r t x D : ℝ}


open Leakage (edge labels)

variable {L H A δ C : ℝ} {k : ℕ}

theorem compare (hs : StripEntropy S M) (hn : 2 ≤ n) (hL : 0 < L) (hH : 0 < H)
    {U : ℝ → ℝ → ℝ} {V : ℝ → ℝ}
    (hl : ∀ z ∈ Ioo 0 L, -flow S n (exp (t+L)) (t+z) ≤ U z (t+z))
    (hu : ∀ z ∈ Ioo 0 H, flow S n (exp (t+H)) (t+z) ≤ V (t+z))
    (hi : IntegrableOn (fun z => U z (t+z)) (Ioo 0 L))
    (hj : IntegrableOn (fun z => V (t+z)) (Ioo 0 H)) :
    polygonCost S n (exp (t+L)) (exp t) - polygonCost S n (exp (t+H)) (exp t) ≤
      (∫ z in Ioo 0 L, U z (t+z)) + ∫ z in Ioo 0 H, V (t+z) := by
  obtain ⟨ha,he⟩ := variation hs hn hL t
  obtain ⟨hb,hf⟩ := variation hs hn hH t
  have hl' := setIntegral_mono_on ha.neg hi measurableSet_Ioo hl
  have hu' := setIntegral_mono_on hb hj measurableSet_Ioo hu
  rw [integral_neg',he] at hl'
  rw [hf] at hu'
  unfold relative at hl' hu'
  linarith only [hl',hu']

theorem compare_label (hs : StripEntropy S M) (hn : 2 ≤ n)
    (hnw : 1000 ≤ (n:ℝ)*w) (hL : log ((n:ℝ)*w*(1/12)) = L)
    (hH : log ((n:ℝ)*w*(1/16)) = H) (hl : 0 < L) (hh : 0 < H)
    {U : ℝ → ℝ → ℝ} {V : ℝ → ℝ} (hU : ∀ z s, 0 ≤ U z s) (hV : ∀ s, 0 ≤ V s)
    (h₁ : ∀ z ∈ Ioo 0 L, -flow S n (exp (t+L)) (t+z) ≤ U z (t+z))
    (h₂ : ∀ q s : ℝ, exp s < q → flow S n q s ≤ V s)
    (hi : IntegrableOn (fun z => U z (t+z)) (Ioo 0 L))
    (hj : IntegrableOn (fun z => V (t+z)) (Ioo 0 H)) :
    max (change S n w t) 0 ≤
      (∫ z in Ioo 0 L, U z (t+z)) + ∫ z in Ioo 0 H, V (t+z) := by
  refine max_le ?_ (add_nonneg (integral_nonneg fun _ => hU _ _) (integral_nonneg fun _ => hV _))
  have he (x z : ℝ) (hx : 0 < x) (hz : log ((n:ℝ)*w*x) = z) :
      radius n w x (exp t) = exp (t+z) := by
    have hp := (by norm_num : (0:ℝ) < 1000).trans_le hnw
    rw [← hz,exp_add,exp_log (mul_pos hp hx),radius,mul_comm]
  rw [change,he _ _ (by norm_num) hL,he _ _ (by norm_num) hH]
  exact compare hs hn hl hh h₁
    (fun z hz => h₂ _ _ (exp_lt_exp.mpr (add_lt_add_right hz.2 t))) hi hj


/-- Time windows can be shifted by any amount along a radial path.
The upper envelope does not depend on the endpoint. -/
theorem translate {V : ℝ → ℝ} (hm : Measurable V) (hn : ∀ s, 0 ≤ V s)
    (hi : ∀ t k, IntegrableOn (fun s => V (t+s)) (Potential.band k))
    (hb : ∀ t, (∫ s in Potential.band k, V (t+s)) ≤ C) (hH : 0 < H) (t : ℝ) :
    IntegrableOn (fun p : ℝ × ℝ => V (t+p.1+p.2)) (Ioo 0 H ×ˢ Potential.band k) ∧
      (∫ z in Ioo 0 H, ∫ s in Potential.band k, V (t+z+s)) ≤ C*H := by
  let f := fun p : ℝ × ℝ => V (t+p.1+p.2)
  have hf : Measurable f := hm.comp ((measurable_const.add measurable_fst).add measurable_snd)
  have hg : IntegrableOn (fun z => ∫ s in Potential.band k, V (t+z+s)) (Ioo 0 H) := by
    refine Integrable.mono_nonneg (integrableOn_const (C := C) measure_Ioo_lt_top.ne)
      hf.stronglyMeasurable.integral_prod_right.aestronglyMeasurable ?_ ?_
    · exact .of_forall fun _ => integral_nonneg fun _ => hn _
    · exact .of_forall fun _ => hb _
  constructor
  · rw [IntegrableOn,Measure.volume_eq_prod,← Measure.prod_restrict]
    refine (integrable_prod_iff hf.aestronglyMeasurable).mpr ⟨.of_forall fun z => hi (t+z) k,?_⟩
    simp only [f,Real.norm_eq_abs,abs_of_nonneg (hn _)]
    exact hg
  have hc : IntegrableOn (fun _ => C) (Ioo (0:ℝ) H) := integrableOn_const measure_Ioo_lt_top.ne
  refine (integral_mono_ae hg hc (.of_forall fun _ => hb _)).trans_eq ?_
  rw [setIntegral_const,smul_eq_mul,volume_real_Ioo,sub_zero,max_eq_left hH.le,mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Edge
end
