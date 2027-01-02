module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Joint.Reflection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Joint.Apart

/-! At all outermost radii read the translated product on one field. The same rounded centers are admissible for the microscopic product control. -/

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

def last (c : Strip T) := c.count - 1

theorem last_lt (c : Strip T) : last c < c.count := Nat.sub_lt c.positive one_pos

def value (μ : FieldLaw 2) (v : Fin m → Strip T) (x : Fin m → Point 2) :=
  ∫ ω, ∏ i, history (v i).test (last (v i)) (Annulus.move (x i) ω) ∂μ.toMeasure

def total (x : Fin m → Point 2) (n : ℕ) (ω : Φ) :=
  ∏ i, history ((W i).test n) (last (v i)) (Annulus.move (x i) ω)

theorem total_limit (hμ : Stress.ConformalLaw μ Δ) (x : Fin m → Point 2) :
    Tendsto (fun n => ∫ ω, total W x n ω ∂μ.toMeasure) atTop (𝓝 (value μ v x)) := by
  have h : Approx μ (fun ω => ∏ i, history (v i).test (last (v i)) (Annulus.move (x i) ω))
      (total W x) :=
    Approx.product (D := univ)
      (f := fun i => history (v i).test (last (v i)) ∘ Annulus.move (x i))
      (g := fun n i => history ((W i).test n) (last (v i)) ∘ Annulus.move (x i))
      fun i _ => ((W i).prefix_limit (last_lt _)).comp (Annulus.move_preserving hμ _)
  exact h.mean

theorem total_continuous (n : ℕ) :
    Continuous (fun q : Φ × (Fin m → Point 2) => total W q.2 n q.1) := by
  refine continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j hj => ?_
  have hj' : j < (v i).count :=
    lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hj)) (last_lt _)
  exact (cylinder_move ((W i).localize n j hj')).comp
    (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))

theorem total_unit (x : Fin m → Point 2) (n : ℕ) (ω : Φ) :
    total W x n ω ∈ Set.Icc (0:ℝ) 1 := by
  have hu i := ((W i).prefix_bound n (last_lt _)).2 (Annulus.move (x i) ω)
  exact ⟨prod_nonneg fun i _ => (hu i).1,
    prod_le_one₀ (fun i _ => (hu i).1) fun i _ => (hu i).2⟩

theorem total_mesh (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun k => law ν S z (a k)) atTop (𝓝 μ)) (x : Fin m → Point 2) (n : ℕ) :
    Tendsto (fun k => Transfer.productWord ν
      (fun i => history ((W i).probe S z (a k) n) (last (v i)))
      (fun i => snap (a k) (x i))) atTop (𝓝 (∫ ω, total W x n ω ∂μ.toMeasure)) := by
  have hu : Tendsto (fun k i => location (a k) (snap (a k) (x i))) atTop (𝓝 x) :=
    tendsto_pi_nhds.mpr fun i => round_center ha _
  refine (moving hS hl hu (F := fun ω u => total W u n ω)
    (total_continuous W n) (fun ω u => total_unit W u n ω)).congr fun k => ?_
  unfold Transfer.productWord
  refine integral_congr_ae (.of_forall fun σ => ?_)
  refine prod_congr rfl fun i _ => ?_
  exact congrArg (history ((W i).test n) (last (v i)))
    (sample_move hS z (a k) (snap (a k) (x i)) σ).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Joint
end
