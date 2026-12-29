module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.ProjectionCost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.WeakZero

/-! Localization on the continuum follows from a scalar estimate
for predicting each fixed field score on the angular table. The
table can itself be unbounded. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical BoundedContinuousFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ} {t : ℝ}
  {h : Realizes ν S p u Q}
  {X Y : ι → Reading} {U : Ultrafilter ι}
  {Ω : Type*} [MeasurableSpace Ω] {M : ProbabilityMeasure Ω}
  {z : Ω → Field 2} {m : Ω → ℝ} {y : Field 2 → ℝ} {D : ι → Set Site}
  {I : Type*} {g : Sheet h l j t I} {x : Ω → I → ℝ}
  {L B H J R : ι → Set Site} {ρ : ι → Measure Spin}
open Recovery.Smooth QFTInfra.Foundation
open Recovery (location)

variable {V : Set (Point 2)}
  {F : Decision I}

def Exposure (h : Realizes ν S p u Q) (l : Filter ι) (j : ι → ℕ)
    (B : ι → Set Site) (V : Set (Point 2)) : Prop :=
  ∀ F : Field 2 →ᵇ ℝ, (∀ ω, F ω ∈ Set.Icc (0:ℝ) 1) →
    ∀ δ > (0:ℝ), ∃ G : Decision (Exterior.Window V), ∀ᶠ i in l,
      loss vacuum (predictOld (B i) (fun σ => F (Window.normalized h (j i) σ)))
        (outside h G (j i)) < δ

theorem Exposure.regional [l.NeBot] (hr : Exposure h l j B V)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hj : Tendsto j l atTop) :
    Regional h l j B V := by
  intro Y hv hb y hy
  refine Seen.of_score hy.integrable fun ε hε => ?_
  let d := ε^2/16
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨F,hf,he⟩ := field_density Q hy.1 hy.2.1 hd
  obtain ⟨G,hg⟩ := hr F hf _ hd
  let T := exteriorTest G
  refine ⟨G,?_⟩
  have ha : (∫ ω, (F ω - T ω) * y ω ∂Q.toMeasure) -
      (∫ ω, (F ω - T ω) * T ω ∂Q.toMeasure) ≤ 4*d := by
    have ht := (hy.2.2 (F-T)).sub (field_limit h hν hS hj ((F-T)*T))
    apply le_of_tendsto ht
    filter_upwards [hg,hb] with i hi hs
    have hx : Valid (fun σ => F (Window.normalized h (j i) σ)) :=
      ⟨F.continuous.measurable.comp ((lattice_scaled hS (probeUnit ν S p)) _).1,fun _ => hf _⟩
    exact (prediction_cost hx (outside_valid h hS G (j i)) (hv i) hs).trans
      (mul_le_mul_of_nonneg_left hi.le (by norm_num))
  have ht := field_cost hy F T (fun _ => G.bound _) ε
  apply (mul_lt_mul_iff_right₀ hε).mp
  change ε * (∫ ω, |y ω - T ω| ∂Q.toMeasure) < ε * ε
  have hd' : ε^2 = 16*d := by unfold d; ring
  linarith only [ht,ha,he,hd,hd']

theorem Exposure.of_relay {C : ℕ → ι → Set Site}
    (hr : ∀ F : Field 2 →ᵇ ℝ, (∀ ω, F ω ∈ Set.Icc (0:ℝ) 1) →
      ∀ ε > (0:ℝ), ∃ n, ∀ᶠ i in l,
        loss vacuum (predictOld (B i) (fun σ => F (Window.normalized h (j i) σ)))
          (predictOld (C n i) (fun σ => F (Window.normalized h (j i) σ))) < ε)
    (hc : ∀ n, Exposure h l j (C n) V) (hS : IsRawField S) :
    Exposure h l j B V := by
  intro F hf ε hε
  obtain ⟨n,hn⟩ := hr F hf _ (half_pos hε)
  obtain ⟨G,hg⟩ := hc n F hf _ (half_pos hε)
  refine ⟨G,?_⟩
  filter_upwards [hn,hg] with i hi hi'
  have hx : Valid (fun σ => F (Window.normalized h (j i) σ)) :=
    ⟨F.continuous.measurable.comp ((lattice_scaled hS (probeUnit ν S p)) _).1,fun _ => hf _⟩
  exact (triangle (predictOld_valid (B i) hx) (predictOld_valid (C n i) hx)
    (outside_valid h hS _ _)).trans_lt ((add_lt_add hi hi').trans_eq (add_halves ε))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
