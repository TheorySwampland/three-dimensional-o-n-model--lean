module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Station.Link
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Price
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Enlarge the two domains on each successive layer by the same fixed width. The prediction errors sum along the route. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Prediction

open Finset Reference
open Trace (Local Buffered Strict)
open Radial.Magnetic.Word.Random (Kernel)
open UniqueCFT.Report (Law)
open Carrier.Balance (batch tape)
open Carrier.Tier (Route)
open Meet.Taylor (table)
open scoped Classical

variable {F A : Type}
    [Fintype F] [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F]
    [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {V I O W W' : Finset Site} {p : Letters F} {n : ℕ} {c D : ℝ}

def charge (b : ℕ) (V : Finset Site) (c D : ℝ) (n : ℕ) :=
  3 * (b:ℝ) * (V.card * (D * Real.exp (-(c*n))))

theorem route (r : Route A F) (hp : Strict p) (hD : 0 ≤ D)
    (hn : 16 ≤ n) (hs : Trace.Barriers c D r p)
    (hi : Buffered I W (r.length*n)) (ho : Buffered O W' (r.length*n))
    (hw : W ⊆ V) (hw' : W' ⊆ V) (he : Disjoint W W') :
    ∃ R : Kernel (Trace.Pattern A V) (Trace.Pattern F V), Local W R.mass ∧
      Accurate (table p hp V) r.kernel R I O (charge r.length V c D n) := by
  induction r generalizing I O with
  | @last F _ _ _ _ K =>
    have hz := hs _ _ (Trace.linked K p)
    rw [Route.length,one_mul] at hi
    obtain ⟨R,hR,ha⟩ := one (Trace.linked K p) hp hD hn hz hi hw (ho.subset.trans hw')
      (he.mono_right ho.subset)
    refine ⟨R,hR,weaken ha ?_⟩
    rw [charge,Route.length,Nat.cast_one,mul_one]
    exact le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg hD (Real.exp_pos _).le)) (by norm_num)
  | @next F C _ _ _ _ _ _ _ _ K r ih =>
    rw [Route.length,Nat.succ_mul] at hi ho
    obtain ⟨I',hi,hI⟩ := hi.split
    obtain ⟨O',ho,hO⟩ := ho.split
    have hl := Trace.linked K p
    obtain ⟨hz,hs'⟩ := hs _ _ hl
    obtain ⟨R,hR,ha⟩ := one hl hp hD hn hz hi (hI.subset.trans hw)
      (ho.subset.trans (hO.subset.trans hw')) (he.mono hI.subset (ho.subset.trans hO.subset))
    obtain ⟨R',hR',ha'⟩ := one hl hp hD hn hz ho (hO.subset.trans hw')
      (empty_subset V) (disjoint_empty_right _)
    obtain ⟨L,hL,hb⟩ := ih (hl.next_strict hp) hs' hI hO
    rw [← output hl hp V] at hb
    refine ⟨_,bind_local hL R,weaken (compose ha ha' hR hR' hb) ?_⟩
    rw [charge,charge,Route.length,Nat.cast_add,Nat.cast_one]
    exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Prediction
end
