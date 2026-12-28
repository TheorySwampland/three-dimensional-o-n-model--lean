module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Extend.Definition

/-!
# A single vanishing radius which retains every fixed comparison

At the m-th accuracy only the first m+1 comparisons are imposed.
Each comparison uses one positive physical height, independent of the
radius being selected. This makes the conclusion stable under passage
to a further subsequence and enlargement of the collection of labels.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ a p u : ℝ}
    {c : Part} {n : ℕ → ℕ} {Z : Local c n} {m : ℕ} {Q : Tests}

namespace Tower

open QFTInfra.Lattice.MaximalCorrelation (axisReflection signedPermutation)
open Shell (mirror mirror_nonneg)

variable {E : Type} [AddCommGroup E] [Module ℝ E] {U V : PointSource n}
    {X Y Z' : Observable} {s t : ℕ} {b : ℝ}

namespace Charge

open WardFlux (jac)
open WardFlux.Single (Killing localAction)

variable {ι : Type} {τ : Fin 3 × Fin 3 → ι} {σ : Fin 2 → ι}
    {H : PointSource.Collection ι} {l : Fin m → ι} {y : Config 2 m}
    {V : Point 2 → Point 2} {g : Point 2 → ℝ}

open Tier.Ward (Velocity)

variable {Y : ι → PointSource n} {i : ι} {v : Velocity} {B R : ℝ}
    {F : ℝ → ℕ → Observable} {r : ℝ → ℕ → ℕ} {W : PointSource n}

/-- The reflected square against a fixed shell. -/
def discrepancy (ν : ProbabilityMeasure (SpinConfiguration 2)) (n : ℕ → ℕ)
    (F : ℝ → ℕ → Observable) (q j : ℕ) (X : Observable) : ℝ :=
  form ν ⌊16 * accuracy q * n j⌋₊ (X - F (accuracy q) j) (X - F (accuracy q) j)

def Consistent (ν : ProbabilityMeasure (SpinConfiguration 2)) (n : ℕ → ℕ)
    (F : ℝ → ℕ → Observable) : Prop :=
  ∀ q : ℕ, ∀ᶠ t in 𝓝[>] (0 : ℝ),
    Tendsto (fun j => discrepancy ν n F q j (F t j)) atTop (𝓝 0)

def Tracks (ν : ProbabilityMeasure (SpinConfiguration 2)) (Y : ι → PointSource n)
    (i : ι) (τ : Fin 3 × Fin 3 → ι) (v : Velocity) (W : PointSource n) : Prop :=
  ∀ q : ℕ, Tendsto (fun j => discrepancy ν n
    (Flux.F Y i τ (weight v.field Visitor.cutoff) v.degree) q j (W.X j)) atTop (𝓝 0)

theorem Consistent.select (h : Consistent ν n F)
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hd : Approximation ν n p B R F r)
    (hi : Fades ν Q n F) :
    ∃ W : PointSource n, W.Singlet ∧ W.Degree p ∧ W.Invisible ν Q ∧
      ∀ q : ℕ, Tendsto (fun j => discrepancy ν n F q j (W.X j)) atTop (𝓝 0) := by
  let P (m j : ℕ) (t : ℝ) := ∀ q : Fin (m+1), |discrepancy ν n F q j (F t j)| ≤ accuracy m
  have he (m : ℕ) : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᶠ j in atTop, P m j t := by
    have ht' : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ q : Fin (m+1),
        Tendsto (fun j => discrepancy ν n F q j (F t j)) atTop (𝓝 0) :=
      eventually_all.mpr fun q => h q
    filter_upwards [ht'] with t ht''
    apply eventually_all.mpr
    intro q
    have hq := (ht'' q).abs
    rw [abs_zero] at hq
    exact hq.eventually_le_const (accuracy_pos m)
  obtain ⟨W, m, t, hs, hd', hi', hm, _, hw⟩ := hd.select hν ht hn hi he
  refine ⟨W, hs, hd', hi', fun q => ?_⟩
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (accuracy_zero.comp hm)
    (.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [hw, hm.eventually_ge_atTop q] with j hj hq
  simp only [Function.comp_apply,hj.1]
  exact hj.2 ⟨q, Nat.lt_succ_of_le hq⟩

theorem Tracks.along (h : Tracks ν Y i τ v W) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Tracks ν (fun a => (Y a).along hφ) i τ v (W.along hφ) :=
  fun q => (h q).comp hφ

theorem Tracks.matches (h : Tracks ν Y i τ v W) {α : Type} {Z : α → PointSource n}
    {a b : α} {σ : Fin 3 × Fin 3 → α} (ha : (Z a).X = (Y i).X)
    (hb : (Z b).X = W.X) (hc : ∀ k, (Z (σ k)).X = (Y (τ k)).X) (q : ℕ) :
    Matches ν Z a b σ v (accuracy q) (16 * accuracy q) := by
  unfold Matches
  simp only [Flux.F, Flux.atom, ha, hb, hc]
  exact h q

end Charge

end Tower

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
