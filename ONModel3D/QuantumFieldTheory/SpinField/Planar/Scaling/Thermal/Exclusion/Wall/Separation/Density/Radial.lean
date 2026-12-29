module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Powers
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Moment.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Radial.System
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball.Law

/-! Use just the mixed moments of the two original readings with
products of component windows outside the central cube. The magnetic
model is that of the given cluster. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat

open Filter MeasureTheory Critical Uniqueness QFTInfra.Foundation
open NonGaussian (betaChi)
open scoped Topology BoundedContinuousFunction
open QFTInfra.LatticeMaximalCorrelation (shift translate)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type} {l : Filter ι} {j : ι → ℕ}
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

open Selection.Letter.Packet.Field.Radial (System)
open Uniqueness.Rank.Radial.Wall.Read (space gain)
open Equator.Rigid (normalizedKernel)
open Bridge.Outward (Represents)

variable {Δ : ℝ} {d : ℕ} {M : System Q Δ}

theorem exterior_outside {ρ : Spacing} (hρ : (d:ℝ)*ρ.val ≤ 2) :
    Chart.exterior d ⊆ Bridge.Outward.outside 0 ρ := by
  rintro y ⟨i,hi⟩
  change ρ.val < Critical.Interaction.radius (y - 0)
  rw [sub_zero]
  have he : |y i| ≤ ‖y‖ := norm_le_pi_norm y i
  exact (lt_of_mul_lt_mul_left (hρ.trans_lt hi) (Nat.cast_nonneg d)).trans_le
    (he.trans (Collision.norm_le_radius y))

def OnRadial (h : Realizes ν S p u Q) (l : Filter ι) (j : ι → ℕ)
    (d : ℕ) (k : Fin 3) (P : ι → Pair) (b : ι → ℕ) (M : System Q Δ) : Prop :=
  ∀ s z : ι → ℕ, (∀ᶠ w in l, |(s w:ℤ)-z w| ≤ b w) →
    ∀ U : Ultrafilter ι, (U : Filter ι) ≤ l →
      ∃ (ρ : Spacing) (ξ : space Q Δ), (d:ℝ)*ρ.val ≤ 2 ∧
        Represents (K := normalizedKernel Q) (Δ := Δ) h U j (Chart.exterior d)
          (fun w => cluster k (P w) (s w) (z w)) 0 ρ (gain Q) M.regular.products ξ

theorem OnRadial.powers (ht : OnRadial h l j d k P b M) (hS : IsRawField S) :
    OnPowers h l j (Chart.exterior d) k P b := by
  intro s z hs U hu
  obtain ⟨ρ,ξ,hρ,hξ⟩ := ht s z hs U hu
  exact ⟨1 + ‖ξ‖^2, by positivity, hξ.polynomial M.positive M.moments M.normalized
    M.geometry.conformal (exterior_outside hρ) hS (fun _ => bounded_cluster ..)⟩

theorem discard_of_radial (g : Sheet h l j t I)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hj : Tendsto j l atTop)
    (hg : g.On L) (hd : ∀ᶠ w in l, D w ⊆ upper i 0 ∩ (A (j w))ᶜ)
    (ho : Opening h A K) (hik : i ≠ k) (hprobe : p ≠ 0) (hB : 0 < B)
    (hn : Tendsto n l atTop) (hr : Tendsto r l atTop)
    (hl : ∀ᶠ w in l, Loaded i (left (n w)) (gap (n w)) (x₀ w) (y₀ w) (r w) B (P w))
    (ha : ∀ᶠ w in l, Layout i k (L w) (A (j w)) (n w) q (b w) (u (j w)))
    (hf : ∀ᶠ w in l, r w ≤ q*n w ∧ -((q*n w:ℕ):ℤ) ≤ x₀ w k ∧
      -((q*n w:ℕ):ℤ) ≤ y₀ w k)
    {d : ℕ} (hd' : 0 < d)
    (hk : ∀ᶠ w in l, box (4*(u (j w)/d)-1) ⊆ K (j w))
    (hs : ∀ᶠ w in l, Shell.Fits (u (j w)/d) (r w) (b w) (x₀ w) (y₀ w))
    (ht : OnRadial h l j d k P b M)
    {c : ℝ} (hc : 0 < c) (hp : ∀ᶠ w in l, c ≤ ((fieldMeasure (P w)).mass : ℝ)) :
    Discards h l j g D (fun w => (normalizedLaw (fieldMeasure (P w))).toMeasure) := by
  exact discard_of_powers g (FirstZero.Ball.law_ne_zero (cluster_unit hν hS hprobe h.cluster).1)
    hν hS hj hg hd ho hik hprobe hB hn hr hl ha hf hd' hk hs (ht.powers hS) hc hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat
end
