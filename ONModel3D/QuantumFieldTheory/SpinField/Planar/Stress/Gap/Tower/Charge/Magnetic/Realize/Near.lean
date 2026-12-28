module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Realize.Near.Polarization

/-!
# Compatibility with physical stress replacement

At every fixed positive lower bound for the physical mirror height, the
replacement is uniformly small for all more distant axial mirrors and
all symmetric polarizations with a prescribed entry bound.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Magnetic

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_vanishing)
open Shell.Visitor (Schedule physical width Compatible)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B C : ℝ}
    {n : ℕ → ℕ} {R : ℕ → ℕ+} {m : ℕ} {u t : ℝ} {q : Fin 3 × Fin 3}

open Shell (mirror)
open Realize.Near (difference packet observed mirror_limit)

variable (hm : Matched ν z Δ B n R)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hs : Schedule Δ B z (mesh ∘ n) R C)

include hν hS h ht hn hs hm in
theorem Matched.uniform_near (hu : 0 < u) {ε : ℝ} (he : 0 < ε) (L : ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ j in atTop, ∀ d : ℕ, u ≤ (mesh (n j)).val * d →
      ∀ A : Tensor, A.IsSymm → (∀ i k, |A i k| ≤ L) →
        mirror ν (difference z Δ B (n j) (R j) (width t (mesh (n j))) A) d ≤ ε := by
  let v := u/2
  have hv : 0 < v := half_pos hu
  let s (j : ℕ) := ⌊v * n j⌋₊
  let E (p : ℝ × ℕ) := ∑ q : Fin 3 × Fin 3, L/2 *
    mirror ν (observed z Δ B (n p.2) (R p.2) q - packet z Δ B (n p.2) p.1 q) (s p.2)
  have hE : Tendsto E ((𝓝[>] (0:ℝ)).curry atTop) (𝓝 0) := by
    have hx := tendsto_finsetSum Finset.univ fun q _ =>
      (mirror_limit hν hS h ht hn hs hm hv q).const_mul (L/2)
    simpa only [E, s, mul_zero, Finset.sum_const_zero] using hx
  have hl := PointSource.fraction_limit hn hv
  filter_upwards [Ioo_mem_nhdsGT hv, eventually_curry_iff.mp (hE.eventually_le_const he)]
    with t hp hb
  have hw : Tendsto (fun j => (mesh (n j)).val * (width t (mesh (n j))).val)
      atTop (𝓝 t) := Shell.Visitor.spread_tendsto (mesh_vanishing.comp hn) hp.1
  filter_upwards [hb, hs.small.eventually_lt hl hv, hw.eventually_lt hl hp.2,
    hl.eventually_le_const (half_lt_self hu)] with j hj hR hw' hv' d hd A hA hL
  have hc {a b : ℕ} (hh : (mesh (n j)).val * a ≤ (mesh (n j)).val * b) : a ≤ b :=
    Nat.cast_le.mp (le_of_mul_le_mul_left hh (mesh (n j)).property)
  exact (Realize.Near.bound hν z Δ B (n j) (s := s j) (hc hR.le) (hc hw'.le)
    (hc (hv'.trans hd)) hA hL).trans hj

include hν hS h ht hn hs hm in
/-- The mirror condition for a rotation sweep follows from the measured
mixed kernel, with no further choice of subsequence. -/
theorem Matched.near {A : Tensor} (hA : A.IsSymm) :
    Compatible (mesh ∘ n) (Class.Near ν Δ B z A (PointSource.stress hn hs A)) := by
  intro m
  let L := ∑ q : Fin 3 × Fin 3, |A q.1 q.2|
  have hL (i j) : |A i j| ≤ L :=
    Finset.single_le_sum (f := fun q : Fin 3 × Fin 3 => |A q.1 q.2|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ (i,j))
  have hε : 0 < 1 / ((m : ℝ) + 1) := by positivity
  filter_upwards [hm.uniform_near hν hS h ht hn hs hε hε L] with t h'
  filter_upwards [h'] with j hj d hd _
  exact hj d hd A hA hL

include hν hS h ht hn hs hm in
theorem Matched.label_near {ι : Type} {Y : ι → PointSource n} {τ : Fin 3 × Fin 3 → ι}
    (hτ : ∀ s, (Y (τ s)).X = (PointSource.stress hn hs (Insertion.pair s)).X)
    (s : Fin 3 × Fin 3) :
    Compatible (mesh ∘ n) (Class.Near ν Δ B z (Insertion.pair s) (Y (τ s))) := by
  unfold Class.Near
  rw [hτ s]
  exact hm.near hν hS h ht hn hs (Insertion.pair_symm s)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Magnetic
end
