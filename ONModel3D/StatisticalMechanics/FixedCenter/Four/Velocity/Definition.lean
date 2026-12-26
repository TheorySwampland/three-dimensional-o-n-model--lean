module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Swing.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Primary

/-! Four phase words of the local angular derivative. The first flag selects an original site or a center, and the second flag adds the required terminal phase shift. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Velocity

open Finset MeasureTheory Real
open Four.Stream (Graph Base Snapshot Profile Table)
open Rotation (turn snapshot rate U W)
open PhaseDiagram
open LeeYang (prior)
open Leaf (Side corner)
open scoped ENNReal NNReal ComplexConjugate Topology

variable {N : ℕ+} {V E : Type} (G : Graph N V E)

def word (p k : Bool) (i : Side E) :=
  if k then Word.shifted G p (!p) i else Word.primary G p i

def radius (p l : Bool) (x : Snapshot N V E) (i : Side E) :=
  if p then ‖G.A x.1.1 (corner G.u G.v i) l‖ else ‖x.1.2 (i.1,l)‖

def size (p l : Bool) (r : Profile N V E) (i : Side E) :=
  if p then ‖G.A r.1.1 (corner G.u G.v i) l‖ else |r.1.2 (i.1,l)|

def amp (r : Profile N V E) (i : Side E) :=
  size G true true r i * size G false true r i

def length (r : Profile N V E) (i : Side E) := |r.2 (i,true)|

theorem size_record (s : ℝ) (p l : Bool) (x : Snapshot N V E) (i : Side E) :
    size G p l (View.record G s x) i = radius G p l x i := by
  cases p <;> simp [size, radius, View.record, View.clear, Stream.Graph.profile, View.norm_pose]

theorem amp_record (s : ℝ) (x : Snapshot N V E) :
    amp G (View.record G s x) = G.amp x.1 true := by
  funext i
  rw [amp, size_record, size_record, Rotation.amp_eq]
  rfl

theorem length_record (s : ℝ) (x : Snapshot N V E) :
    length (View.record G s x) = G.T x.1 s x.2 true := by
  funext i
  exact abs_of_nonneg (norm_nonneg _)

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

def coeff (t : E → ℝ) (s : ℝ) (p k : Bool) (x : Snapshot N V E) (i : Side E) :=
  if k then s * ((U G t s x i + W G t s x i) / G.T x.1 s x.2 true i) *
    (radius G p false x i * radius G (!p) true x i)
  else U G t s x i * (radius G p false x i / radius G p true x i)

def weight (t : E → ℝ) (s : ℝ) (p k : Bool) (r : Profile N V E) (i : Side E) :=
  let u := Leaf.terminal G.u G.v (amp G r) t s (length r) i
  let w := Leaf.central G.u G.v (amp G r) t s (length r) i
  if k then s * ((u + w) / length r i) * (size G p false r i * size G (!p) true r i)
  else u * (size G p false r i / size G p true r i)

theorem weight_record (t : E → ℝ) (s : ℝ) (p k : Bool) (x : Snapshot N V E) (i : Side E) :
    weight G t s p k (View.record G s x) i = coeff G t s p k x i := by
  simp only [weight, coeff, size_record, amp_record, length_record, U, W]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Velocity
end
