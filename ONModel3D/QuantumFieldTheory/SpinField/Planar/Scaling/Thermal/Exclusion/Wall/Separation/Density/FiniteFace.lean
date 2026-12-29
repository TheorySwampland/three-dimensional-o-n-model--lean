module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Panel

/-! Erase weakly invisible tests beyond the opening while retaining
a finite magnetic sheet on the original plane. The remaining tail
condition concerns the prediction of the neutral pair alone. -/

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

def left (n : ℕ) : ℤ := -2*(gap n:ℤ)

theorem descent_path (hik : i ≠ k) (hn : Tendsto n l atTop)
    (ha : ∀ᶠ w in l, Layout i k (L w) (A (j w)) (n w) q (b w) (u (j w))) (m : ℕ) :
    Path u l j i k L A (left ∘ n) 0 b (descent i n m) := by
  let c := fun w => n w / (m+1)
  let h₁ := fun w => -(gap (c w):ℤ)
  refine ⟨c,(2*q+1)*(2*(m+1)),h₁,h₁,(Nat.tendsto_div_const_atTop
    (Nat.succ_ne_zero m)).comp hn,?_⟩
  filter_upwards [ha,hn.eventually_ge_atTop (m+1)] with w hw hu
  refine ⟨?_,hw.lane hik hu⟩
  have hg : gap (c w) ≤ gap (n w) := gap_mono (Nat.div_le_self _ _)
  change -2*(gap (n w):ℤ) + gap (c w) ≤ -(gap (c w):ℤ) ∧
    -(gap (c w):ℤ) ≤ -(gap (c w):ℤ) ∧ -(gap (c w):ℤ) + gap (c w) ≤ 0
  omega

theorem strip_dominates (hT : Current.BoundedTwist) (hik : i ≠ k)
    (hn : Tendsto n l atTop) (hr : Tendsto r l atTop) (hB : 0 < B)
    (hl : ∀ᶠ w in l, Loaded i (left (n w)) (gap (n w)) (x₀ w) (y₀ w) (r w) B (P w))
    (ha : ∀ᶠ w in l, Layout i k (L w) (A (j w)) (n w) q (b w) (u (j w)))
    (hf : ∀ᶠ w in l, r w ≤ q*n w ∧ -((q*n w:ℕ):ℤ) ≤ x₀ w k ∧
      -((q*n w:ℕ):ℤ) ≤ y₀ w k) :
    Dominates l (fun w => strip i (n w) (L w)) (fun _ => vacuum)
      (fun w => (fieldMeasure (P w)).toMeasure) := by
  refine compact_slab (a := left ∘ n) (b := fun w => -(gap (n w):ℤ)) (d := 0)
    (e := fun w => (gap (n w):ℤ)) (c := fun w => (q*n w:ℕ)) (q := 34*q)
    hT hik hB hr hn hl ?_ (ha.mono fun _ hw => hw.region) ?_
  · refine .of_forall fun w => ?_
    change -2*(gap (n w):ℤ) + gap (n w) ≤ -(gap (n w):ℤ) ∧ -(gap (n w):ℤ) ≤ 0 ∧
      0 + gap (n w) ≤ (gap (n w):ℤ)
    omega
  filter_upwards [ha,hf] with w hw hfw
  refine ⟨hw.side hik,?_⟩
  rw [Nat.mul_assoc]
  omega

theorem discard (g : Sheet h l j t I)
    (hQ : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hj : Tendsto j l atTop)
    (hg : g.On L) (hd : ∀ᶠ w in l, D w ⊆ upper i 0 ∩ (A (j w))ᶜ)
    (ho : Opening h A K) (ht : Tails l j K k P b)
    (hik : i ≠ k) (hT : Current.BoundedTwist) (hB : 0 < B)
    (hn : Tendsto n l atTop) (hr : Tendsto r l atTop)
    (hl : ∀ᶠ w in l, Loaded i (left (n w)) (gap (n w)) (x₀ w) (y₀ w) (r w) B (P w))
    (ha : ∀ᶠ w in l, Layout i k (L w) (A (j w)) (n w) q (b w) (u (j w)))
    (hf : ∀ᶠ w in l, r w ≤ q*n w ∧ -((q*n w:ℕ):ℤ) ≤ x₀ w k ∧
      -((q*n w:ℕ):ℤ) ≤ y₀ w k)
    (hs : ∀ᶠ w in l, Shelter k (K (j w)) (x₀ w) (y₀ w) (r w) (b w))
    {c : ℝ} (hc : 0 < c) (hp : ∀ᶠ w in l, c ≤ ((fieldMeasure (P w)).mass : ℝ)) :
    Discards h l j g D (fun w => (normalizedLaw (fieldMeasure (P w))).toMeasure) := by
  have hu : ∀ᶠ w in l, Loaded i (left (n w)) 0 (x₀ w) (y₀ w) (r w) B (P w) := by
    filter_upwards [hl] with w hw
    exact ⟨hw.low,hw.high,hw.below,(add_le_add_left
      (Int.natCast_nonneg _) _).trans hw.above⟩
  refine discard_paths (m := atTop) (w := descent i n) (a₀ := left ∘ n) (a₃ := 0)
    g hQ hν hS hj hg hd ho ht hik hT hB hr hu hs hc hp
    (strip_dominates hT hik hn hr hB hl ha hf) (.of_forall fun _ => strip_contains ..)
    ?_ (descent_small h i (ha.mono fun _ hw => hw.unit))
    (.of_forall (descent_path hik hn ha))
  exact .of_forall fun m => .of_forall fun _ _ hx =>
    strip_mem i (gap_mono (Nat.div_le_self _ (m+1))) hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat
end
