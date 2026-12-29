module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Empirical
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Select a fixed number of empirical bridge points measurably
as the observed report varies. A countable dense table of candidates
suffices because the weighted error is continuous. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank.Empirical

open MeasureTheory Filter
open Recovery.Block.Compact (continuous_mean compact_integrable empirical)
open scoped ENNReal

variable {Z X Y : Type} [TopologicalSpace Z] [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace Z] [BorelSpace X] [BorelSpace Y]
    [CompactSpace Z] [CompactSpace X] [CompactSpace Y] [T2Space Z] [T2Space X] [T2Space Y]
    [SecondCountableTopology Z] [SecondCountableTopology X] [SecondCountableTopology Y]
    [Nonempty Y]

private theorem density_probability {A : Type} [TopologicalSpace A] [CompactSpace A]
    [MeasurableSpace A] [BorelSpace A] (α : Measure A) [IsFiniteMeasure α]
    {p : A → ℝ} (hp : Continuous p) (hn : ∀ x, 0 ≤ p x) (h1 : (∫ x, p x ∂α) = 1) :
    IsProbabilityMeasure (α.withDensity (fun x => ENNReal.ofReal (p x))) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (compact_integrable hp) (.of_forall hn),h1,ENNReal.ofReal_one]

private theorem integral_density {A : Type} [MeasurableSpace A] (α : Measure A)
    {p : A → ℝ} (hp : Measurable p) (hn : ∀ x, 0 ≤ p x) (f : A → ℝ) :
    (∫ x, f x ∂α.withDensity (fun x => ENNReal.ofReal (p x))) = ∫ x, p x*f x ∂α := by
  rw [integral_withDensity_eq_integral_toReal_smul hp.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hn _),smul_eq_mul]

variable (α : Measure X) (β : Measure Y)
    (p : Z × X → ℝ) (q : Z × Y → ℝ) (f : Z × X × Y → ℝ)

def mean (z : Z) (x : X) := ∫ y, q (z,y) * f (z,x,y) ∂β

def sample (z : Z) (x : X) {n : ℕ} (u : Fin n → Y) :=
  (n:ℝ)⁻¹ * ∑ i, f (z,x,u i)

def cost {n : ℕ} (z : Z) (u : Fin n → Y) :=
  ∫ x, p (z,x) * |mean β q f z x - sample f z x u| ∂α

omit [MeasurableSpace Z] [MeasurableSpace X] [BorelSpace Z] [BorelSpace X]
    [T2Space Y] [SecondCountableTopology Y] [Nonempty Y] in
theorem continuous_mean_family [IsFiniteMeasure β] (hq : Continuous q) (hf : Continuous f) :
    Continuous (fun a : Z × X => mean β q f a.1 a.2) :=
  continuous_mean ((hq.comp (continuous_fst.fst.prodMk continuous_snd)).mul
    (hf.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))))

omit [MeasurableSpace Z] [BorelSpace Z] [Nonempty Y] in
theorem continuous_cost [IsFiniteMeasure α] [IsFiniteMeasure β] {n : ℕ}
    (hp : Continuous p) (hq : Continuous q) (hf : Continuous f) :
    Continuous (fun a : Z × (Fin n → Y) => cost α β p q f a.1 a.2) := by
  let τ (a : (Z × (Fin n → Y)) × X) : Z × X := (a.1.1,a.2)
  have hτ : Continuous τ := continuous_fst.fst.prodMk continuous_snd
  have ha : Continuous (fun a : (Z × (Fin n → Y)) × X =>
      sample f a.1.1 a.2 a.1.2) :=
    continuous_const.mul (continuous_finsetSum _ fun i _ =>
      hf.comp (continuous_fst.fst.prodMk (continuous_snd.prodMk
        ((continuous_apply i).comp continuous_fst.snd))))
  exact continuous_mean ((hp.comp hτ).mul
    (((continuous_mean_family β q f hq hf).comp hτ).sub ha).abs)

theorem empirical_family [IsFiniteMeasure α] [IsFiniteMeasure β] {n : ℕ} {ε c : ℝ}
    (hp : Continuous p) (hq : Continuous q) (hf : Continuous f)
    (hpn : ∀ z x, 0 ≤ p (z,x)) (hqn : ∀ z y, 0 ≤ q (z,y))
    (hp1 : ∀ z, (∫ x, p (z,x) ∂α) = 1) (hq1 : ∀ z, (∫ y, q (z,y) ∂β) = 1)
    (hb : ∀ a, |f a| ≤ c) (hε : 0 < ε) (hn : 0 < (n:ℝ)) (hv : c^2 ≤ n * (ε/2)^2) :
    ∃ u : Z → Fin n → Y, Measurable u ∧ ∀ z, cost α β p q f z (u z) ≤ ε := by
  classical
  have hcost := continuous_cost α β p q f (n := n) hp hq hf
  have hpoint (z : Z) : ∃ u : Fin n → Y, cost α β p q f z u < ε := by
    let A := α.withDensity (fun x => ENNReal.ofReal (p (z,x)))
    let B := β.withDensity (fun y => ENNReal.ofReal (q (z,y)))
    have hp' : Continuous (fun x => p (z,x)) := hp.comp (continuous_const.prodMk continuous_id)
    have hq' : Continuous (fun y => q (z,y)) := hq.comp (continuous_const.prodMk continuous_id)
    let _ : IsProbabilityMeasure A := density_probability α hp' (hpn z) (hp1 z)
    let _ : IsProbabilityMeasure B := density_probability β hq' (hqn z) (hq1 z)
    have hf' : Continuous (fun a : X × Y => f (z,a.1,a.2)) :=
      hf.comp (continuous_const.prodMk continuous_id)
    obtain ⟨u,hu⟩ := empirical A B hf' (fun a => hb (z,a.1,a.2))
      (div_pos hε (by norm_num)) hn hv
    have hhalf : ε/2 < ε := by linarith only [hε]
    refine ⟨u,lt_of_le_of_lt ?_ hhalf⟩
    change (∫ x, |(∫ y, f (z,x,y) ∂B) - sample f z x u| ∂A) ≤ ε/2 at hu
    rw [integral_density α hp'.measurable (hpn z)] at hu
    simp_rw [show ∀ x, (∫ y, f (z,x,y) ∂B) = mean β q f z x from
      fun x => integral_density β hq'.measurable (hqn z) _] at hu
    exact hu
  obtain ⟨s,hs⟩ := TopologicalSpace.exists_dense_seq (Fin n → Y)
  have hfind (z : Z) : ∃ i, cost α β p q f z (s i) < ε :=
    hs.exists_mem_open (isOpen_lt (hcost.comp (continuous_const.prodMk continuous_id)) continuous_const)
      (hpoint z)
  let j (z : Z) := Nat.find (hfind z)
  have hj : Measurable j := measurable_find hfind fun i =>
    measurableSet_lt (hcost.comp (continuous_id.prodMk continuous_const)).measurable measurable_const
  refine ⟨s ∘ j,(measurable_of_countable s).comp hj,fun z => ?_⟩
  exact (Nat.find_spec (hfind z)).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank.Empirical
end
