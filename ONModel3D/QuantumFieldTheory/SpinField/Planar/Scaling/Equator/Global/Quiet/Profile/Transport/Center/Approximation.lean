module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Center.Difference
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Approximate the marked derivative by the two partially blanked lattice
integrals and the full-source denominator. All three have the same outer gate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward

open Critical NonGaussian Filter MeasureTheory StatisticalMechanics Real Set
open Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Insertion (Frame PositiveSource CompactSource cut cut_mem cut_one cut_zero)
open Rigid.Special.Source.Insertion (bulk cov)
open scoped Topology

variable {F : Frame} {a : Velocity} {x y o : Point 2} {i : Fin 3}
    {f ω : Point 2 → ℝ} {B L D u v r M K H : ℝ}

open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.LatticeMaximalCorrelation (shift_sub)
open Selection.Observation.Estimate.Discrete (Raw)
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open Rigid.Special.Source.Insertion (point_bounded)

variable {ν : State} {g : Gauge F.ν B} {c : Costs F.ν}
    {U : Raw} {z : Site} {d b e A : ℝ} {X Y : Observable}

open Rigid.Special.Source.Insertion (mean_smul mean_sub mean_add Density)
open Rigid.Special.Source.Lattice (siteAt site_measurable cell_change)
variable {Z : Observable} {ι : Type} {S T : Point 2 → Observable}

open Selection.Speed (spacing)
open Construction.Displacement (step)
open QFTInfra.LatticeMaximalCorrelation renaming shift → translateMark

variable {I : Finset Site} {j : Fin 3} {w : Site} {χ : Site → ℝ}

open Insertion (cut_scale cut_smooth cut_compact Edge)
variable {p q v₀ : Point 2} {C J : ℝ}

open Insertion (Pricing Rate expense)
open Equator.Quiet.Profile.Price (Exponential Hole)
variable {P : Pricing F.ν B} {q₀ : Hole} {G : Point 2 → ℝ}

open Rigid.Special.Source.Flux (Stage)
open QFTInfra.LatticeMaximalCorrelation (shift_zero)
variable {κ : Primitive.Control} {W : ℝ → FieldLaw 2} {O : Set (FieldLaw 2)}
    {T N R q p L₀ C₀ J₀ Z₀ A₀ D₀ H₀ : ℝ} {m n k : ℕ}

namespace Engine

def model (E : Engine F B) (q v : ℝ) (f ω : Point 2 → ℝ) (i : Fin 3) :=
  E.centerAt q f ω i F.A - magneticWeight F q f ω * E.centerAt v f ω i (F.point 0) -
    F.one q 0 f ω * E.denominator f ω i

def modelCost (E : Engine F B) (κ : Primitive.Control) (q v J L K C N : ℝ) :=
  E.scalarFee κ q J L K + C * E.pointFee v L + N * E.denominatorCost

variable {E : Engine F B}

theorem Valid.model (h : Valid E) (ha : ScalarInput E κ q J L K)
    (hf : Regular B E.D M f ω) (hv : 4*E.b+34*E.u ≤ v) (hb : 4096*E.b ≤ v)
    (hs : 10^8*v ≤ 1) (hw : |magneticWeight F q f ω| ≤ C)
    (hn : |F.one q 0 f ω| ≤ N) (i : Fin 3) :
    |marked F q i f ω - E.model q v f ω i| ≤ E.modelCost κ q v J L K C N := by
  have h₁ := h.scalar ha hf i
  have h₂ := h.magnetic hf hv hb hs ha.shell i
  have h₃ := h.denominator hf i
  have hh := mul_le_mul hw h₂ (abs_nonneg _) ((abs_nonneg _).trans hw)
  have ht := mul_le_mul hn h₃ (abs_nonneg _) ((abs_nonneg _).trans hn)
  rw [marked_eq E.g.price.free h.fine.smooth h.system.defect.scalar.bounded hf,Engine.model,
    sub_sub_sub_comm,sub_sub_sub_comm (scalarVariation F q f ω i),← mul_sub,← mul_sub]
  refine (abs_sub ..).trans (add_le_add ((abs_sub ..).trans (add_le_add h₁ ?_)) ?_)
  · rwa [abs_mul]
  rwa [abs_mul]

theorem Valid.magnetic_weight (h : Valid E) (hf : Regular B E.D M f ω)
    (hl : Laws F q E.U L E.c) :
    |magneticWeight F q f ω| ≤ (E.c.first L + (3+E.H))*B := by
  have hc := counter_le h.system.slope hl.count.coefficient ω 0
  have he : F.correction q 0 ω = counter F q ω 0 := by
    rw [Frame.correction,Frame.position_zero,counter]
  rw [magneticWeight,abs_mul,abs_of_nonneg (hf.range 0).1,he]
  exact mul_le_mul hc (hf.range 0).2 (hf.range 0).1 ((abs_nonneg _).trans hc)

end Engine

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
