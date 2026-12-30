module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Digit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Choose
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Plane.Local

/-! Compressed finite readings and their lifts to the moving plane.
Positive heat after a reading leaves precisely the corresponding
row multiplier and an integer power of the transfer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open Recovery.Plane.Hole (Reading)
open Equator.Rigid.Special.Axis.Probe (measurable_value value_bound)
open Recovery.Plane (face face_le)
open Recovery.Plane.Sheet (mul mul_ae mul_norm mul_adjoint)
open Ultra

open Light.Plane (InRect rectangle count)
open Equator.Rigid.Special.Axis
open Equator.Rigid.Special.Axis.Probe (Fits)

variable {U : Ultrafilter ℕ} {V : Ultrafilter Index} {t : ℕ → ℝ}
    (b : ℕ → Band) (hv : (V : Filter Index) ≤ mesh U) (ht : Tendsto t U atTop)

def wholeCut (f : ℕ → Reading) : operators (family b) :=
  ⟨fun i => cut (b i) (f i),1,fun i => cut_norm (b i) (f i)⟩

theorem embed_cut (f : ℕ → Reading) (x : sections (family b)) :
    operator V (Reading.multiplier f) (embed b hv (vector U x)) =
      embed b hv (operator U (wholeCut b f) (vector U x)) := by
  rw [embed_vector,operator_vector,operator_vector,embed_vector]
  apply vector_eq
  apply Eventually.filter_mono hv
  apply eventually_mesh.mpr
  refine .of_forall fun i => ?_
  have hs := (selected_limit (b i) (pure i)).eventually (eventually_ge_atTop (f i).s)
  rw [eventually_mesh,eventually_pure] at hs
  filter_upwards [hs] with n hn
  filter_upwards [hn] with k hk
  exact restrict_cut (b i) f (i,n,k) hk (x.val i)

def readDigit (f : ℕ → Reading) := observe b hv ht (Reading.multiplier f)

theorem digit_self (f : ℕ → Reading) : IsSelfAdjoint (readDigit b hv ht f) := by
  change star _ = _
  rw [readDigit,star_observe,Transfer.multiplier_dagger]

variable {d e : ℂ} {f : ℕ → Reading}

include hv in
theorem digit_rect (hf : ∀ i, Fits t (rectangle d e) i (f i)) :
    ∃ P, InRect V t (rectangle d e) P ∧ Wave.On V P (Reading.multiplier f) := by
  let A (i : ℕ) := (f i).s.image Prod.fst
  refine ⟨fun i _ => A i,⟨d,e,Set.Subset.refl _,.of_forall fun p x hx => ?_⟩,
    Reading.multiplier_on f A hv (fun _ _ hj => Finset.mem_image_of_mem Prod.fst hj)⟩
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
  exact hf p.1 j hj

theorem digit_local (hf : ∀ i, Fits t (rectangle d e) i (f i)) :
    readDigit b hv ht f ∈ localNet b hv ht (rectangle d e) ∧ ‖readDigit b hv ht f‖ ≤ 1 := by
  obtain ⟨P,hp,hx⟩ := digit_rect hv hf
  exact ⟨observe_mem b hv ht hp hx,observe_bound b hv ht hp.framed hx
    (.of_forall (Reading.multiplier_norm f))⟩

theorem digit_action (hf : ∀ i, Fits t (rectangle d e) i (f i))
    {s : ℝ} (hs : 0 < s) {x : Hilbert b hv ht} {y : sections (family b)}
    (hy : realize b hv ht x = embed b hv (vector U y)) :
    realize b hv ht (time b hv ht ((s:ℂ) * Complex.I) (readDigit b hv ht f x)) =
      embed b hv (vector U (act (wholePower b (count t s)) (act (wholeCut b f) y))) := by
  obtain ⟨P,hp,hx⟩ := digit_rect hv hf
  have hz : 0 < ((s:ℂ) * Complex.I).im := by simpa using hs
  rw [readDigit,heat_observe b hv ht hp.framed hx hz,hy,embed_cut,clock_embed b hv ht hs,
    operator_vector,operator_vector]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane
end
