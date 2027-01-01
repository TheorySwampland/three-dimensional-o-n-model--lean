module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Lift.Clipped
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Record
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A coarse clipped arm and its parent marker are compared after a single block on the fine cylinder. The measurement remains on the lifted original ring. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Lift

open Filter Finset Real TreeJet WordJet PowerSeries Reference
open Meet.Reading (project)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Expansion ℕ A X} {s k j m b N : ℕ} {n : ℤ} {x : X}
    {S T : Finset Site} {K : Channel b A} {r η M : ℝ}

open Survey (Index shell thickness)
open Expense (pointKernel)
open Entry (support sample Output)
open Wedge (Matches)
variable [Nonempty A] {g : ℕ} {K₀ : Channel (width m) A}
    {Y : Signal.Mark → ℕ × Finset Site} {mark : Fin 2 → A → ℝ}
    {w : List Signal.Mark} {D δ c B r' H E : ℝ}

local notation "Y₀" => Entry.thin m g j
local notation "S₀" => Survey.sites K₀ Y₀ w

omit [Nonempty A] in
theorem member (i : Index w) : (w.get i).1 ∈ S₀ :=
  Survey.included K₀ Y₀ w i (by simp [Survey.support])

set_option maxHeartbeats 1500000 in
theorem raised (hp : Baseline U s n) (hq : Baseline U s (n+1))
    (hc : Consistent U s n) (hc' : Consistent U s (n+1))
    (ha : Survey.Advances K₀ (U n) (U (n+1)) s x k N η)
    (h : Leaf.Directional (Survey.panel K₀ Y₀ mark w)
      (Profile.test U s (n+1)) x k r H δ c B j)
    (hw : Expense.Record K₀ g j w) (hn : S₀ ⊆ box N)
    (hr : 0 ≤ r') (hu : r' ≤ r) (ht : r' ≤ 1)
    (hH : 1 ≤ H) (hδ : 0 ≤ δ) (hd : δ ≤ 1/2) (hM : 2*H ≤ M)
    (i : Index w)
    (e : support K₀ (single (w.get i).1) ⊆ T)
    (e' : support K₀ (deeper (Y₀ (w.get i))) ⊆ T)
    (hf : ∀ y, testNorm k r' (read mark
      (Leaf.normalizer K₀ Y₀ mark U s (n+1) x (w.get i)) (w.get i).2.2 y) ≤ M) :
    let a := w.get i
    let v := Leaf.normalizer K₀ Y₀ mark U s (n+1) x a
    let F := Leaf.forecast K₀ Y₀ mark U s (n+1) x a k r H δ
    let Q := table hp T x
    let R := sample K₀ (deeper (Y₀ a)) e'
    Matches Q R k r' F (source Q (sample K₀ (single a.1) e)
      (at_site a.1 (read mark v a.2.2)) R)
      (((k:ℝ)+1)*(exp (-c*j)*Leaf.defect k B)+2*((k:ℝ)+1)*η*M) := by
  intro a v F Q R
  have hx := read_self hq hc' h (fun l => (hw.single l).within) i
    (member (K₀ := K₀) (g := g) (j := j) i)
  have hb (o : Output A (Y₀ a)) : testNorm k r' (F o) ≤ M :=
    (clipped hH hδ hd hr hu _).trans hM
  exact transfer hp hq hc ha hn hr ht (by linarith only [hH,hM]) (Y₀ a)
    (member i) (hw.single i).within (absent hw.interior g j a) e e' hf hb (smaller hr hu hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Lift
end
