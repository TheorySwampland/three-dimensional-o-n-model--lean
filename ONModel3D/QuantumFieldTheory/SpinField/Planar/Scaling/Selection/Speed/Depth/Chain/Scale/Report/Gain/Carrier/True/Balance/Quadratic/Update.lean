module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Estimate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Limit.Follow

/-! The posterior and the finite charge on one grouped word.
Only the cost of the private record and the size of the local block enter the bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset MeasureTheory Reference UniqueCFT.Report
open Meet.Reading (Hilbert)
open Meet.Taylor (table)
open Meet.Restart.Layer (translate)
open Recovery.Letter (Word)
open Tier (Route Slim lo)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Feedback (summed)
open Real (exp)
open scoped Classical

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {hp : ∀ S x, 0 < entries p S x} {hq : ∀ S x, 0 < entries q S x}
    {P : Precision} {i j k n s N I : ℕ} {c d D : ℝ}
    {m : ℕ} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {r : Route A (Word A m)} {μ : Schedule} {p' q' : Letters A}
    {hp' : ∀ S x, 0 < entries p' S x} {hq' : ∀ S x, 0 < entries q' S x}
    {f f' : ∀ i, Word A i → ℝ} {b : ℝ}

def updateWord (μ : Schedule) (r : Route A (Word A m)) (u : Law (Word (Word A m) N))
    (F : Word (Word A m) N → ℝ) (y : Word A N) :=
  (u.posterior (batch r.kernel) y).mean F +
    routeSource μ 0 (u.bind (batch r.kernel)) r u y

theorem expand_updateWord (hr : r.kernel = Meet.Terminal.rule hc 0)
    (hh : Homogeneous p) (hp : ∀ S x, 0 < entries p S x) (hp' : ∀ S x, 0 < entries p' S x)
    (ht : K.push p = p') (P : Precision) (f : ∀ i, Word A i → ℝ) (hs : s ≤ N) (μ : Schedule) :
    (Hilbert.tests p').expand (box N) (updateWord μ r (blockTable p hp m N)
        (placed (localBlock P m s f) N 0)) =
      lo hp' N (advance hh hp ht ((Hilbert.tests p).expand (box s) (trimmed P f s))) +
        (Hilbert.tests p').expand (box N) (source μ r p p' hp hp' N) := by
  rw [predict_block hr hh hp hp' ht P f hs,Contact.expand_add]
  unfold updateWord source
  rw [block_output hr hp hp' ht]

variable {U : Type} [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {J : Word A m → Law U} {a : U → A} {G : Book (Word A m) U}

theorem Track.update_bound (t : Track A r J a G)
    {u : Law (Word (Word A m) N)} (hm : Within P m) (hs : Within P s)
    (hG : ∀ x S, |G (box N) u x (box N) S| ≤ P.H)
    (μ : Schedule) (f : ∀ i, Word A i → ℝ) (y : Word A N) :
    |updateWord μ r u (placed (localBlock P m s f) N 0) y| ≤ P.H^5 := by
  have hz : (0 : Site) ∈ box N := by
    simp [StatisticalMechanics.PhaseDiagram.Pressure.box_mem_iff]
  have he : 2*P.H ≤ P.H^2 := by
    simpa only [pow_one] using P.increase (by norm_num : (2:ℝ) ≤ 256) 1
  rw [updateWord,← t.conditioned]
  refine P.abs_add (j := 2) (Law.abs_mean_bound _ (placed_bound (P.pow_pos 4).le
    (chunk_bound hm hs f) N 0)) ?_
  exact ((t.image u).bound (fun x => μ.change_bound hz (hG x)) y).trans he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
