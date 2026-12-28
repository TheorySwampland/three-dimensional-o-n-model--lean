module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Dual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Near
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Law

/-! Transfer the radial dual estimate to the full two-source measure
on an arbitrary fixed box. The near point may vary with the width.
The same estimate holds for events on the original spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Distance

open Filter MeasureTheory
open Delete.Exterior (limits evaluate Near)
open Stress.Fixed (IsBoundedObservable prediction prediction_smul)
open Stress.Fixed.Construction (freeCube prediction_eq_integral prediction_le_integral wall_integral)
open scoped Topology ENNReal

variable {ι κ : Type*} {l : Filter ι} {m : Filter κ} {N : ι → ℕ}
  {V : ℝ → κ → ι → Wall.Observable} {d s ε r y : ℝ} {i : ι} {e : κ}
  {P : ℝ × κ × ι → Pair} {a : κ → ℝ} {X : κ → ι → Wall.Observable}

def Ball (k : ℕ) (F : Stress.Fixed.Observable) : Prop :=
  Measurable F ∧ DependsOn F (box k : Set Site) ∧ ∀ σ, F σ ∈ Set.Icc (0:ℝ) 1

theorem Ball.bounded {k : ℕ} {F : Stress.Fixed.Observable} (hf : Ball k F) :
    IsBoundedObservable F :=
  ⟨hf.1,1,fun σ => (abs_of_nonneg (hf.2.2 σ).1).trans_le (hf.2.2 σ).2⟩

theorem unit {p : Pair} {k : ℕ} {F : Stress.Fixed.Observable}
    (hk : 0 < k) (hr : 0 < r) (hp : prediction p.X k ≤ r) (hf : Ball k F) :
    prediction (r⁻¹ • (⇑p.X * F)) k ≤ 1 := by
  have hi := IsBoundedObservable.of_continuous p.X.continuous
  have he : prediction p.X k = ∫ σ, p.X σ ∂(freeCube k).toMeasure := by
    rw [prediction_eq_integral hi.1, ← wall_integral hk (hi.integrable (freeCube k))]
    exact integral_congr_ae (.of_forall fun _ => abs_of_nonneg (integral_nonneg p.near_nonneg))
  rw [prediction_smul,abs_of_pos (inv_pos.mpr hr),inv_mul_le_iff₀ hr,mul_one]
  have hh := (hi.mul hf.bounded).integrable (freeCube k)
  refine (prediction_le_integral hk (hi.mul hf.bounded).1 hh).trans
    (le_trans ?_ (he.ge.trans hp))
  apply integral_mono hh.abs (hi.integrable _)
  intro σ
  change |p.X σ * F σ| ≤ p.X σ
  rw [abs_of_nonneg (mul_nonneg (p.near_nonneg _) (hf.2.2 σ).1)]
  exact mul_le_of_le_one_right (p.near_nonneg _) (hf.2.2 σ).2

theorem source (p : Pair) {F : Stress.Fixed.Observable} (hr : 0 < r)
    (hy : ∀ σ, p.Y σ = y ^ (2 * d) * V y e i σ) :
    (∫ σ, F σ ∂(fieldMeasure p).toMeasure) =
      r * evaluate V d y e i (r⁻¹ • (⇑p.X * F)) := by
  change (∫ σ, F σ ∂vacuum.withDensity (fun σ => ENNReal.ofReal (p.source σ))) = _
  rw [integral_withDensity_eq_integral_toReal_smul p.source_measurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top),evaluate,← integral_const_mul,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [ENNReal.toReal_ofReal (p.source_nonneg σ),smul_eq_mul,Pi.smul_apply,Pi.mul_apply]
  rw [Pair.source,hy]
  field_simp

/-- The scale of the angular reading and the error tolerance are fixed
before either of the two exterior positions. -/
def Uniform (l : Filter ι) (m : Filter κ) (N : ι → ℕ) (P : ℝ × κ × ι → Pair) : Prop :=
  ∀ s > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ y : ℝ in atTop, ∀ᶠ y' : ℝ in atTop,
    ∀ᶠ z in m.curry l, ∀ F : Stress.Fixed.Observable, Ball ⌊s * N z.2⌋₊ F →
      |(∫ σ, F σ ∂(fieldMeasure (P (y,z))).toMeasure) -
        ∫ σ, F σ ∂(fieldMeasure (P (y',z))).toMeasure| ≤ ε

theorem uniform (hn : Tendsto N l atTop) (hx : Near (limits l m) (fun z => N z.2.2) P d)
    (hX : Exclusion.Detection.Positive.Represents l m a d X P)
    (hV : Delete.Exterior.Represents l m V d P)
    (hu : ∀ s > (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ y : ℝ in atTop, ∀ᶠ y' : ℝ in atTop,
      ∀ᶠ z in m.curry l, ∀ F : Stress.Fixed.Observable, IsBoundedObservable F →
        DependsOn F (box ⌊s * N z.2⌋₊ : Set Site) → prediction F ⌊s * N z.2⌋₊ ≤ 1 →
        |evaluate V d y z.1 z.2 F - evaluate V d y' z.1 z.2 F| ≤ ε) :
    Uniform l m N P := by
  obtain ⟨A,hA,hp⟩ := hx
  intro s hs ε hε
  let r := A / s ^ d
  have hr : 0 < r := by unfold r; positivity
  have hk : ∀ᶠ z in m.curry l, 0 < ⌊s * N z.2⌋₊ :=
    eventually_curry_iff.mpr (.of_forall fun _ =>
      ((tendsto_nat_floor_mul_atTop _ hs).comp hn).eventually (eventually_gt_atTop 0))
  filter_upwards [hu s hs _ (div_pos hε hr),eventually_curry_iff.mp hX,
    eventually_curry_iff.mp hV,eventually_curry_iff.mp (hp s hs)] with y hy h₁ h₂ h₃
  filter_upwards [hy,eventually_curry_iff.mp hX,eventually_curry_iff.mp hV]
    with y' hy' h₁' h₂'
  filter_upwards [hy',h₁,h₁',h₂,h₂',h₃,hk] with z hz hX₁ hX₂ hY₁ hY₂ hp' hk' F hf
  let p := P (y,z)
  have he : (P (y',z)).X = p.X :=
    ContinuousMap.ext fun σ => (hX₂ σ).trans (hX₁ σ).symm
  have hi := (IsBoundedObservable.of_continuous p.X.continuous).mul hf.bounded
  have hd : DependsOn (r⁻¹ • (⇑p.X * F)) (box ⌊s * N z.2⌋₊ : Set Site) := by
    intro σ τ ho
    change r⁻¹ * (p.X σ * F σ) = r⁻¹ * (p.X τ * F τ)
    rw [hf.2.1 ho, show p.X σ = p.X τ from hp'.1 ho]
  have hb := hz _ (hi.smul _) hd (unit (p := p) hk' hr hp'.2 hf)
  rw [source _ hr hY₁,source _ hr hY₂,he,← mul_sub,abs_mul,abs_of_pos hr]
  exact (le_div_iff₀' hr).mp hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Distance
