module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Cell.Loss
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Defect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Energy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Far.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Cost.Transport

/-! The deterministic projection defect bound integrated against the
actual report experiment. First condition on the pins, then average
over the pinned configurations. Both stages use the same inequalities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse.Error

open MeasureTheory ProbabilityTheory Filter Matrix
open StatisticalMechanics Critical NonGaussian Posterior
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open StatisticalMechanics.FixedCenter.Five
open Posterior.Precision

local instance : Nonempty (Spin 2) := ⟨exterior 0 0⟩

private theorem average {Ω L I : Type} [MeasurableSpace Ω] [Fintype L] [Fintype I]
    (ρ : Measure Ω) (d : ℝ) (f : L → Ω → ℝ) (g : I → Ω → ℝ)
    (a b c : L → Ω → ℝ)
    (hf : ∀ p, Integrable (f p) ρ) (hg : ∀ i, Integrable (g i) ρ)
    (ha : ∀ p, Integrable (a p) ρ) (hb : ∀ p, Integrable (b p) ρ)
    (hc : ∀ p, Integrable (c p) ρ)
    (h : ∀ x, (∑ p, f p x) - (∑ i, g i x) ≤
      4 * (∑ p, a p x) + 4 * (∑ p, b p x) + d * ∑ p, c p x) :
    (∑ p, ∫ x, f p x ∂ρ) - (∑ i, ∫ x, g i x ∂ρ) ≤
      4 * (∑ p, ∫ x, a p x ∂ρ) + 4 * (∑ p, ∫ x, b p x ∂ρ) +
      d * ∑ p, ∫ x, c p x ∂ρ := by
  have hi {K : Type} [Fintype K] {F : K → Ω → ℝ} (H : ∀ i, Integrable (F i) ρ) :
      Integrable (fun x => ∑ i, F i x) ρ := integrable_finsetSum _ fun i _ => H i
  have he {K : Type} [Fintype K] {F : K → Ω → ℝ} (H : ∀ i, Integrable (F i) ρ) :
      (∑ i, ∫ x, F i x ∂ρ) = ∫ x, ∑ i, F i x ∂ρ :=
    (integral_finsetSum _ fun i _ => H i).symm
  have hu := (hi ha).const_mul (4 : ℝ)
  have hv := (hi hb).const_mul (4 : ℝ)
  have hw := (hi hc).const_mul d
  have huv : Integrable (fun x => 4 * (∑ i, a i x) + 4 * ∑ i, b i x) ρ := hu.add hv
  have hleft : Integrable (fun x => (∑ i, f i x) - ∑ i, g i x) ρ := (hi hf).sub (hi hg)
  have hright : Integrable (fun x =>
      4 * (∑ i, a i x) + 4 * (∑ i, b i x) + d * ∑ i, c i x) ρ := huv.add hw
  rw [he hf,he hg,he ha,he hb,he hc,← integral_sub (hi hf) (hi hg),
    ← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_add hu hv,← integral_add huv hw]
  exact integral_mono hleft hright h

variable {J : Type} [Fintype J] {G : J × Fin 2 → Observable}

private theorem shift_sub (μ : Grid.Law) (hG : ∀ i, Measurable (G i))
    {X Z : Observable} (hX : Continuous X) (hZ : Continuous Z)
    (y : Precision.Sample (SpinConfiguration 2) (J × Fin 2)) :
    shiftMean μ G (X - Z) y = shiftMean μ G X y - shiftMean μ G Z y := by
  have he := White.shift_add μ hG (x := X-Z) (hX.sub hZ) hZ y
  rw [sub_add_cancel] at he
  exact eq_sub_of_add_eq he.symm

private theorem change_bound (μ : Grid.Law) (hG : ∀ i, Measurable (G i))
    {X : Observable} {D : ℝ} (hX : ∀ σ, |X σ| ≤ D) (m : J → Bool)
    (y : Precision.Sample (SpinConfiguration 2) (J × Fin 2)) :
    |(Precision.mean μ G X y - Precision.mean μ (reveal G (Cost.select m) 0) X y) ^ 2|
      ≤ (D + D) ^ 2 := by
  let R := reveal G (Cost.select m) 0
  have hp := post_probability μ hG (Precision.report G y)
  have hq := post_probability μ (Cost.masked_measurable hG m) (Precision.report R y)
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _)
    ((abs_sub _ _).trans (add_le_add (abs_mean (post μ G (Precision.report G y)) hX)
      (abs_mean (post μ R (Precision.report R y)) hX))) _

private theorem change_inner (μ : Grid.Law) (hG : ∀ i, Measurable (G i))
    {X : Observable} (hX : Continuous X) (m : J → Bool) :
    Integrable (fun y => (Precision.mean μ G X y -
      Precision.mean μ (reveal G (Cost.select m) 0) X y) ^ 2)
      (μ.toMeasure.prod (Heat.noise (J × Fin 2))) := by
  obtain ⟨D,hd⟩ := compact_bound hX
  have hm := (measurable_mean μ hG hX.measurable).sub
    (measurable_mean μ (Cost.masked_measurable hG m) hX.measurable)
  exact .of_bound (hm.pow_const 2).aestronglyMeasurable ((D+D)^2)
    (.of_forall fun y => (Real.norm_eq_abs _).le.trans (change_bound μ hG hd m y))

private theorem change_outer (μ : Grid.Law) (S : Finset Site)
    (hG : ∀ i, Measurable (G i)) {X : Observable} (hX : Continuous X) (m : J → Bool) :
    Integrable (fun e => Cost.change (Far.prior μ S e) G X m) (μ.toMeasure.map (read S)) := by
  have hm : Measurable fun e => (Far.prior μ S e).toMeasure :=
    (condDistrib id (read S) μ.toMeasure).measurable
  obtain ⟨D,hd⟩ := compact_bound hX
  refine .of_bound (Cost.measurable_change _ hm hG hX.measurable m).aestronglyMeasurable
    ((D+D)^2) (.of_forall fun e => ?_)
  rw [Real.norm_eq_abs]
  exact abs_mean _ (change_bound (Far.prior μ S e) hG hd m)

private theorem shift_change (μ : Grid.Law) (G : J × Fin 2 → Observable)
    (X : Observable) (m : J → Bool)
    (y : Precision.Sample (SpinConfiguration 2) (J × Fin 2)) :
    Precision.mean μ G X y - Precision.mean μ (reveal G (Cost.select m) 0) X y =
      shiftMean μ G X y - shiftMean μ (reveal G (Cost.select m) 0) X y := by
  rw [shiftMean,shiftMean,sub_sub_sub_cancel_right]

variable {I : Type} [Fintype I] (N : Nets) (r : ℕ) (ω : Nets.Sample)
    (j : I → Nets.Label) (A : Finset I)

private theorem price_loss (hwidth : ∀ i ∈ A, 4 * (N.k : ℝ)^2 ≤ N.length (j i).1)
    (hf : ∀ i ∈ A, Cell.Full N r ω (j i)) (μ : Grid.Law)
    {X : Cell.Row N r ω j A × Fin 2 → Observable} {Z : I × Fin 2 → Observable}
    (hG : ∀ i, Continuous (G i)) (hX : ∀ p, Continuous (X p)) (hZ : ∀ i, Continuous (Z i))
    (mask : I → J → Bool) :
    let R := fun i => reveal G (Cost.select (mask i)) 0
    (∑ p, price μ G (X p)) -
      (∑ i, price μ G (White.project (Cell.matrix N r ω j A) X i)) ≤
      4 * (∑ p : Cell.Row N r ω j A × Fin 2, Cost.change μ G (X p) (mask p.1.1.val)) +
      4 * (∑ p : Cell.Row N r ω j A × Fin 2,
        price μ (R p.1.1.val) (X p - Z (p.1.1.val,p.2))) +
      24 / (N.k : ℝ) * (∑ p : Cell.Row N r ω j A × Fin 2,
        price μ (R p.1.1.val) (Z (p.1.1.val,p.2))) := by
  intro R
  let U := Cell.matrix N r ω j A
  let K := Cell.Row N r ω j A × Fin 2
  have hm := fun i => (hG i).measurable
  have hr (i : I) (u) : Measurable (R i u) := Cost.masked_measurable hm _ _
  refine average (μ.toMeasure.prod (Heat.noise (J × Fin 2))) (24 / (N.k : ℝ))
    (fun p y => shiftMean μ G (X p) y ^ 2)
    (fun i y => shiftMean μ G (White.project U X i) y ^ 2)
    (fun (p : K) y => (Precision.mean μ G (X p) y -
      Precision.mean μ (R p.1.1.val) (X p) y) ^ 2)
    (fun (p : K) y => shiftMean μ (R p.1.1.val) (X p - Z (p.1.1.val,p.2)) y ^ 2)
    (fun (p : K) y => shiftMean μ (R p.1.1.val) (Z (p.1.1.val,p.2)) y ^ 2)
    (fun p => White.integrable_shift μ hm (hX p))
    (fun i => White.integrable_shift μ hm (White.continuous_project U hX i))
    (fun p => change_inner μ hm (hX p) _)
    (fun p => White.integrable_shift μ (hr _) ((hX p).sub (hZ _)))
    (fun p => White.integrable_shift μ (hr _) (hZ _)) ?_
  intro y
  have hs (p : K) : shiftMean μ (R p.1.1.val) (X p - Z (p.1.1.val,p.2)) y =
      shiftMean μ (R p.1.1.val) (X p) y -
        shiftMean μ (R p.1.1.val) (Z (p.1.1.val,p.2)) y :=
    shift_sub μ (hr _) (hX p) (hZ _) y
  have ht (p : K) : Precision.mean μ G (X p) y - Precision.mean μ (R p.1.1.val) (X p) y =
      shiftMean μ G (X p) y - shiftMean μ (R p.1.1.val) (X p) y :=
    shift_change μ G _ _ y
  simp_rw [White.shift_project μ hm U hX y,hs,ht]
  exact Cell.loss_le N r ω j A hwidth hf
    (fun p => shiftMean μ G (X p) y)
    (fun p => shiftMean μ (R p.1.1.val) (X p) y)
    (fun i => shiftMean μ (R i.1) (Z i) y)

theorem integrated_loss (hwidth : ∀ i ∈ A, 4 * (N.k : ℝ)^2 ≤ N.length (j i).1)
    (hf : ∀ i ∈ A, Cell.Full N r ω (j i)) (μ : Grid.Law) (S : Finset Site)
    {X : Cell.Row N r ω j A × Fin 2 → Observable} {Z : I × Fin 2 → Observable}
    (hG : ∀ i, Continuous (G i)) (hX : ∀ p, Continuous (X p)) (hZ : ∀ i, Continuous (Z i))
    (mask : I → J → Bool) :
    let R := fun i => reveal G (Cost.select (mask i)) 0
    difference μ S G X (Cell.matrix N r ω j A) ≤
      4 * (∑ p : Cell.Row N r ω j A × Fin 2, ∫ e,
        Cost.change (Far.prior μ S e) G (X p) (mask p.1.1.val) ∂μ.toMeasure.map (read S)) +
      4 * (∑ p : Cell.Row N r ω j A × Fin 2,
        gain μ (read S) (R p.1.1.val) (X p - Z (p.1.1.val,p.2))) +
      24 / (N.k : ℝ) * (∑ p : Cell.Row N r ω j A × Fin 2,
        gain μ (read S) (R p.1.1.val) (Z (p.1.1.val,p.2))) := by
  intro R
  let U := Cell.matrix N r ω j A
  let K := Cell.Row N r ω j A × Fin 2
  let ρ := μ.toMeasure.map (read S)
  let κ := condDistrib id (read S) μ.toMeasure
  have hm := fun i => (hG i).measurable
  have hr (i : I) (u) : Measurable (R i u) := Cost.masked_measurable hm _ _
  exact average ρ (24 / (N.k : ℝ))
    (fun p e => price (Far.prior μ S e) G (X p))
    (fun i e => price (Far.prior μ S e) G (White.project U X i))
    (fun (p : K) e => Cost.change (Far.prior μ S e) G (X p) (mask p.1.1.val))
    (fun (p : K) e => price (Far.prior μ S e) (R p.1.1.val) (X p - Z (p.1.1.val,p.2)))
    (fun (p : K) e => price (Far.prior μ S e) (R p.1.1.val) (Z (p.1.1.val,p.2)))
    (fun p => integrable_price ρ κ hm (hX p))
    (fun i => integrable_price ρ κ hm (White.continuous_project U hX i))
    (fun p => change_outer μ S hm (hX p) _)
    (fun p => integrable_price ρ κ (hr _) ((hX p).sub (hZ _)))
    (fun p => integrable_price ρ κ (hr _) (hZ _))
    (fun e => price_loss N r ω j A hwidth hf (Far.prior μ S e) hG hX hZ mask)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse.Error
end
