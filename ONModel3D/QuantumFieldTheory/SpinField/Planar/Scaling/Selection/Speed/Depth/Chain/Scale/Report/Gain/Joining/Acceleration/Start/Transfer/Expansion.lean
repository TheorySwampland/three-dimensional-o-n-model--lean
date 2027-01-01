module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.BulkRow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.ExteriorMap

/-! The same real radius and coefficient bounds apply simultaneously to every finite support and every measurable part of its insertion region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Transfer

open Filter MeasureTheory Set
open Letter.Period.Magnetic (N normal)
open scoped Topology

variable {P Q R : Type} [MeasurableSpace P] [MeasurableSpace Q] [MeasurableSpace R]

open Network.Flow.Room
open Support (Carrier Fiber)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {q : Flow.Sphere}
    {r u K c : ℝ} {w v : Flow.Family} {X : Finset Site} {a : Wide}

namespace Bulk

open Network.Volume (Space)
open Local (tone cap site region)
open Start.Contact (Setup)

variable {b : ℝ} {y : Space}

open scoped NNReal

variable {x : ℝ → Kernel} {s : ℝ≥0} {t : ℝ} {θ a₀ : Wide}
    {E : Set (Flow.Family × Space)}

theorem arc (ha : AnalyticAt ℝ x 0) (h : ∀ t, Law F T u r b a₀ (x t)) :
    ∃ K ≥ (1:ℝ), ∃ s > (0:ℝ≥0), ∀ᶠ t in 𝓝 (0:ℝ),
      ‖t‖ < (s:ℝ) ∧ Nonempty (Expansion x K s t) := by
  apply center x ha (fun t => (h t).normal)
  intro t p f hf
  have he : f = 0 := Table.ext fun y => hf y trivial
  rw [he,map_zero]
  rfl

def rate (F : Frame κ) (T : Tuning κ) (b r K : ℝ) :=
  max 1 (costPerUnit F T b r) * K

theorem rate_one (F : Frame κ) (T : Tuning κ) (b r : ℝ) (hK : 1 ≤ K) :
    1 ≤ rate F T b r K := one_le_mul_of_one_le_of_one_le (le_max_left _ _) hK

theorem cost_bound (hb : Size F u r b) (T : Tuning κ) (e : Expansion x K s t) (n : ℕ) :
    costPerUnit F T b r * ‖e.z n‖ ≤ (rate F T b r K)^(n+1) := by
  rw [rate,mul_pow]
  have h := (le_max_right 1 (costPerUnit F T b r)).trans
    (le_self_pow₀ (le_max_left _ _) (Nat.succ_ne_zero n))
  exact mul_le_mul h (e.bound n) (norm_nonneg _) ((costPerUnit_pos hb T).le.trans h)

def rows (hb : Size F u r b) (hE : MeasurableSet E) (e : Expansion x K s t)
    (hs : 0 < s) (h : ∀ y, Law F T u r b a₀ (x y)) (X : Finset Site) (a : Wide) (n : ℕ) :
    Local.Row F u r X (rate F T b r K ^ (n+1)) :=
  (row (law_coeff e hs h n) hb hE a X).enlarge (cost_bound hb T e n)

end Bulk

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
