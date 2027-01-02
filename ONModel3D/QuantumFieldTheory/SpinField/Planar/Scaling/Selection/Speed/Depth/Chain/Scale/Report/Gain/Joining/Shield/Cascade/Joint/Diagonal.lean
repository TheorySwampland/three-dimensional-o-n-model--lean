module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Joint.Full
import Mathlib.Tactic.Positivity

/-! Fix a diagonal of the mesh sequence after listing all required single means, prefix mirror means and the one translated joint mean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Joint

open Critical NonGaussian Filter MeasureTheory
open QFTInfra.Foundation (Point)
open Letter.Packet.Field
open Recovery.Strong
open Critical.Interaction (radius)
open scoped Classical Topology

local notation "Φ" => Field 2
local notation "Ω" => SpinConfiguration 2

variable {μ Q : FieldLaw 2} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {S : LatticeFamily} {p : RealTest} {Δ : ℝ}
    {z : Spacing → Spacing} {a : ℕ → Spacing}
    {U : Set (Point 2)} {X Y : Field 2 → ℝ}

open Planar.Recovery (location)
open Annulus (region beyond)
open QFTInfra.Lattice.MaximalCorrelation (axisReflection translate)
variable {T : ℝ} {b r R : Spacing} {m : ℕ}

open Stress.Fixed Stress.Fixed.Construction
open Division (UnitTest)
open Finset
variable {c : Strip T} {n j k : ℕ}

variable {v : Fin m → Strip T} {x : Fin m → Point 2}
    (W : ∀ i, Draw μ (v i))

def tolerance (n : ℕ) : ℝ := 1/(n+1)

theorem precise {f : ℕ → ℝ} {x : ℝ} (h : Tendsto f atTop (𝓝 x)) (n : ℕ) :
    ∀ᶠ k in atTop, dist (f k) x ≤ tolerance n :=
  h.eventually (Metric.closedBall_mem_nhds x (by unfold tolerance; positivity))

theorem limit_of_error {f g : ℕ → ℝ} {x : ℝ}
    (h : ∀ n, dist (f n) (g n) ≤ tolerance n) (hg : Tendsto g atTop (𝓝 x)) :
    Tendsto f atTop (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero] at hg ⊢
  have ht : Tendsto tolerance atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hl := ht.add hg
  rw [zero_add] at hl
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun n => (dist_triangle _ _ _).trans (add_le_add (h n) le_rfl)) hl

open Draw (mirrorValue mirrorSample)

structure Match (S : LatticeFamily) (z : Spacing → Spacing) (ν : ProbabilityMeasure Ω)
    (x : Fin m → Point 2) (n : ℕ) (b : Spacing) : Prop where
  first : ∀ i j, j < (v i).count →
    dist (∫ σ, (W i).probe S z b n j σ ∂ν.toMeasure)
      (∫ ω, (W i).test n j ω ∂μ.toMeasure) ≤ tolerance n
  double : ∀ i j, j < (v i).count →
    dist (mirrorSample ν (extent b ((v i).radius j)) (history ((W i).probe S z b n) j))
      (mirrorValue μ ((v i).radius j) (history ((W i).test n) j)) ≤ tolerance n
  full : dist (Transfer.productWord ν
    (fun i => history ((W i).probe S z b n) (last (v i))) (fun i => snap b (x i)))
    (∫ ω, total W x n ω ∂μ.toMeasure) ≤ tolerance n

theorem diagonal (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun k => law ν S z (a k)) atTop (𝓝 μ)) (x : Fin m → Point 2) :
    ∃ u : ℕ → ℕ, Tendsto u atTop atTop ∧ ∀ n, Match W S z ν x n (a (u n)) := by
  have hh (n : ℕ) : ∃ k, n ≤ k ∧ Match W S z ν x n (a k) := by
    have hs := eventually_all.mpr fun i => eventually_all.mpr fun j : Fin (v i).count =>
      (precise ((W i).one hS hl n j.isLt) n).and
        (precise ((W i).mirror_mesh hS ha hl n j.isLt) n)
    obtain ⟨k,hk,h₁,h₂⟩ := ((eventually_ge_atTop n).and
      (hs.and (precise (total_mesh W hS ha hl x n) n))).exists
    exact ⟨k,hk,fun i j hj => (h₁ i ⟨j,hj⟩).1,fun i j hj => (h₁ i ⟨j,hj⟩).2,h₂⟩
  choose u hu hv using hh
  exact ⟨u,tendsto_atTop_mono hu tendsto_id,hv⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Joint
end
