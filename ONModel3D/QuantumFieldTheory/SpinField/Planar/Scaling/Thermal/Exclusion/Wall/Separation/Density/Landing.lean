module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Displaced
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.WallSource
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.ApproxField

/-! Remove the small normal displacement of a magnetic decision
using absolute continuity on one fixed finite slab. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat

open Filter MeasureTheory Critical Uniqueness QFTInfra.Foundation
open NonGaussian (betaChi)
open scoped Topology BoundedContinuousFunction
open QFTInfra.LatticeMaximalCorrelation (shift translate)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ}
  {h : Realizes ν S p u Q} {t : ℝ} {I : Type*} {g : Sheet h l j t I}
  {v : ι → Site} {x : Point 2} {W : ι → Reading}

open Stress.Fixed (IsBoundedObservable)
open NonGaussian.Threshold (reflected free_at_chi)
open StatisticalMechanics.PhaseDiagram.XY (freeState)
open Recovery.Block.Unit (Moving)
open Stress.Fixed.Shell.Slide (raw upper lower ratioCost)

variable {A : ℕ → Set Site} {K : ℕ → Finset Site} {P : ι → Pair} {D L : ι → Set Site}
    {i k : Fin 3} {n r b : ι → ℕ} {q : ℕ} {s z : ι → ℕ}

variable {x₀ y₀ : ι → Site} {a₀ a₁ a₂ a₃ : ι → ℤ} {B : ℝ}

variable {κ : Type*} {m : Filter κ} [NeBot m] {w : κ → ι → Site} {H : ι → Set Site}

theorem land (g : Sheet h l j t I) (F : Decision I)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hj : Tendsto j l atTop)
    (hg : g.On L) (hm : ∀ a, Measurable (W a)) (hb : ∀ a σ, |W a σ| ≤ 1)
    {ρ : ι → Measure Spin} [∀ a, IsFiniteMeasure (ρ a)]
    (hd : Dominates l H (fun _ => vacuum) ρ)
    (hs : ∀ᶠ a in l, L a ⊆ H a)
    (ht : ∀ᶠ r in m, ∀ᶠ a in l, ∀ x ∈ L a, w r a + x ∈ H a)
    (hw : Tendsto (placement h (j ∘ Prod.snd) (Function.uncurry w)) (m.curry l) (𝓝 0))
    (hz : ∀ᶠ r in m, Tendsto
      (fun a => ∫ σ, shift (w r a) (g.score F a) σ * W a σ ∂ρ a) l (𝓝 0)) :
    Tendsto (fun a => ∫ σ, g.score F a σ * W a σ ∂ρ a) l (𝓝 0) := by
  have hl : Tendsto (@Prod.snd κ ι) (m.curry l) l := by
    refine tendsto_def.mpr fun s h' => ?_
    exact eventually_curry_iff.mpr (.of_forall fun _ => h')
  have hh := small_move g F hν hS hj hl hw
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,he⟩ := hd _ (half_pos hε)
  have hu := eventually_curry_iff.mp (hh.eventually_lt_const hδ)
  obtain ⟨r,hr,h₁,h₂⟩ := (ht.and (hu.and hz)).exists
  filter_upwards [hg.decision F,he,hs,hr,h₁,Metric.tendsto_nhds.mp h₂ _ (half_pos hε)]
    with a ha he' hs' hr' h₁' h₂'
  have hx := g.valid hS F a
  have hy := shift_valid hx (w r a)
  have hk : loss (ρ a) (shift (w r a) (g.score F a)) (g.score F a) < ε/2 :=
    he' _ (hy.gap hx) (gap_on (shift_on ha hr') (ha.mono hs')) h₁'
  have hp := score_loss (hy.int (ρ a)) (hx.int (ρ a)) (hm a)
    (fun σ => (Real.norm_eq_abs _).trans_le (hb a σ))
  rw [one_mul,abs_sub_comm] at hp
  simp_rw [mul_comm (W a _)] at hp
  rw [Real.dist_eq] at h₂' ⊢
  exact (abs_sub_le ..).trans_lt ((add_lt_add (hp.trans_lt hk) h₂').trans_eq (add_halves ε))

theorem discard_paths (g : Sheet h l j t I)
    (hQ : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hj : Tendsto j l atTop)
    (hg : g.On L) (hd : ∀ᶠ a in l, D a ⊆ upper i (a₃ a) ∩ (A (j a))ᶜ)
    (ho : Opening h A K) (ht : Tails l j K k P b)
    (hik : i ≠ k) (hT : Current.BoundedTwist) (hB : 0 < B) (hr : Tendsto r l atTop)
    (hl : ∀ᶠ a in l, Loaded i (a₀ a) (a₃ a) (x₀ a) (y₀ a) (r a) B (P a))
    (hs : ∀ᶠ a in l, Shelter k (K (j a)) (x₀ a) (y₀ a) (r a) (b a))
    {c : ℝ} (hc : 0 < c) (hp : ∀ᶠ a in l, c ≤ ((fieldMeasure (P a)).mass : ℝ))
    (hh : Dominates l H (fun _ => vacuum) (fun a => (fieldMeasure (P a)).toMeasure))
    (hL : ∀ᶠ a in l, L a ⊆ H a)
    (hv : ∀ᶠ d in m, ∀ᶠ a in l, ∀ x ∈ L a, w d a + x ∈ H a)
    (hw : Tendsto (placement h (j ∘ Prod.snd) (Function.uncurry w)) (m.curry l) (𝓝 0))
    (hpath : ∀ᶠ d in m, Path u l j i k L A a₀ a₃ b (w d)) :
    Discards h l j g D (fun a => (normalizedLaw (fieldMeasure (P a))).toMeasure) := by
  intro W hm hb hW hz F
  refine land g F hν hS hj hg hm hb (hh.normalize hc hp) hL hv hw ?_
  filter_upwards [hpath] with d he
  exact displaced g F hQ hν hS hj hg hz hm hb
    ((hW.and hd).mono fun _ ha => ha.1.mono ha.2) ho ht hik hT hB hr hl hs hc hp he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat
end
