module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Edge.Lower.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Edge.Lower.Charge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The lower radial estimate retains the nonuniform part of the arm
budget with a coefficient independent of the number of sides. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Edge

open Filter Set MeasureTheory Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner
open UniqueCFT.Entropy.Sweep.Inner.Polygon
open UniqueCFT.Geometry.Polygon
open Window.Pulse

variable {S : Finset Sweep.Site → ℝ} {M q t L A δ C v : ℝ} {n k : ℕ}

private theorem product {U : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hm : Measurable (Function.uncurry U)) (hp : ∀ z s, 0 ≤ U z s)
    (hi : ∀ z, IntegrableOn (fun s => U z (t+z+s)) (Potential.band k))
    (hg : IntegrableOn g (Ioo 0 L))
    (hb : ∀ z ∈ Ioo 0 L, (∫ s in Potential.band k, U z (t+z+s)) ≤ g z) :
    IntegrableOn (fun p : ℝ × ℝ => U p.1 (t+p.1+p.2)) (Ioo 0 L ×ˢ Potential.band k) ∧
      (∫ z in Ioo 0 L, ∫ s in Potential.band k, U z (t+z+s)) ≤ ∫ z in Ioo 0 L, g z := by
  have hf : Measurable (fun p : ℝ × ℝ => U p.1 (t+p.1+p.2)) := by
    change Measurable (Function.uncurry U ∘ fun p : ℝ × ℝ => (p.1,t+p.1+p.2))
    exact hm.comp (measurable_fst.prodMk ((measurable_const.add measurable_fst).add measurable_snd))
  have ht : IntegrableOn (fun z => ∫ s in Potential.band k, U z (t+z+s)) (Ioo 0 L) := by
    refine Integrable.mono_nonneg hg hf.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      (.of_forall fun _ => integral_nonneg fun _ => hp ..) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz using hb z hz
  refine ⟨?_,setIntegral_mono_on ht hg measurableSet_Ioo hb⟩
  rw [IntegrableOn,Measure.volume_eq_prod,← Measure.prod_restrict]
  refine (integrable_prod_iff hf.aestronglyMeasurable).mpr ⟨.of_forall hi,?_⟩
  simp only [Real.norm_eq_abs,abs_of_nonneg (hp _ _)]
  exact ht

private theorem integrated (hL : 0 < L) (hn : 2 ≤ n) {A δ B : ℝ}
    (hA : 1 ≤ A) (hδ : 0 ≤ δ) (hB : 0 ≤ B) :
    IntegrableOn (fun z => 8 * (A * kernel n L z + δ) + 8 * (n:ℝ)^(1/4:ℝ) * B) (Ioo 0 L) ∧
      (∫ z in Ioo 0 L, 8 * (A * kernel n L z + δ) + 8 * (n:ℝ)^(1/4:ℝ) * B) ≤
        (24 + 8*B) * (A * (n:ℝ)^(1/4:ℝ) + δ) * (1+L) := by
  obtain ⟨hi,hk⟩ := kernel_integral hL hn
  have hj : IntegrableOn (fun _ => δ) (Ioo 0 L) := integrableOn_const measure_Ioo_lt_top.ne
  have hu : IntegrableOn (fun _ => 8 * (n:ℝ)^(1/4:ℝ) * B) (Ioo 0 L) :=
    integrableOn_const measure_Ioo_lt_top.ne
  have hv : IntegrableOn (fun z => 8 * (A * kernel n L z + δ)) (Ioo 0 L) :=
    ((hi.const_mul A).add hj).const_mul (8:ℝ)
  refine ⟨hv.add hu,?_⟩
  rw [integral_add hv hu,integral_const_mul,integral_add (hi.const_mul _) hj,
    integral_const_mul,setIntegral_const,setIntegral_const,
    volume_real_Ioo,sub_zero,max_eq_left hL.le,smul_eq_mul,smul_eq_mul]
  let N := (n:ℝ) ^ (1/4:ℝ)
  have hA' := zero_le_one.trans hA
  have hn' : 0 ≤ N := by unfold N; positivity
  have h₁ : N * B * L ≤ B * (A*N + δ) * (1+L) := by
    rw [mul_comm N B]
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      ((le_mul_of_one_le_left hn' hA).trans (le_add_of_nonneg_right hδ)) hB)
      (le_add_of_nonneg_left zero_le_one) hL.le (by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hk hA'
  linarith only [h₁,h₂,hδ,mul_nonneg hδ hL.le]

theorem lower (hs : StripEntropy S M) (hf : FlipInvariant S)
    (hx : ∀ t, 0 ≤ Tube.reading S t) (hb : Leakage.SlopeBudget S) : Lower S := by
  intro k
  obtain ⟨B,hB,hb'⟩ := moment_window hs hf hb k
  refine ⟨24 + 8*B,2,by positivity,fun n hn L hL => ⟨lowerCost S n L,
    lowerCost_measurable hs hf hn L,lowerCost_nonneg hs hf hn L,?_,?_⟩⟩
  · intro t z hz
    exact negative_flow hs hf (hx _) hn (exp_lt_exp.mpr (by linarith only [hz.2]))
      (shortSide_valid hn L z).1 (shortSide_le hn hz.2 t)
  intro t A δ hA hδ ha
  obtain ⟨hi,hh⟩ := integrated hL hn hA hδ hB
  have hj (z : ℝ) : IntegrableOn (fun s => lowerCost S n L z (t+z+s)) (Potential.band k) :=
    ((arm_integrable hs (shortSide_valid hn L z).1 (t+z) k).const_mul _).add
      ((bounded_integrable hs (moment_measurable hs hf) (moment_bound hs hf) (t+z) k).const_mul _)
  obtain ⟨hu,hg⟩ := product (lowerCost_measurable hs hf hn L)
    (lowerCost_nonneg hs hf hn L) hj hi (fun _ hz => lowerCost_le hs hf hn hA hb' ha hz)
  exact ⟨hu,hg.trans hh⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Edge
end
