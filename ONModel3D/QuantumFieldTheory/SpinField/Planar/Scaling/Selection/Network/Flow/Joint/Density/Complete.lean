module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Seam
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Count
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Response
import Mathlib.Tactic.NormNum

/-! Recover the complete response as the uncut answer and the sum over every individual mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open MeasureTheory Module
open QFTInfra.Foundation (Point)
open Letter.Period Letter.Period.Magnetic.Germ

variable {κ J : Type} [MeasurableSpace κ] [CommRing J] [Algebra ℝ J]
    {F : Frame κ} {o : F.Tables} {r : ℕ} {u : Wide}
    {x : (Fin r → ℝ) → Table.Map F.Tone}
    (D : Fin r → MvPowerSeries (Fin r) ℝ) (M : ℕ)
    (π : Reading (Separated.Quotient D M) J) (T : Fin r → J)
    {N : Tuning κ} (A : Motor F N r o)
    {H : Family → Sphere → J}
    (hx : AnalyticAt ℝ x 0) (h₀ : x 0 = F.slice o u.width)
    (h : ∀ {a : Family × Sphere}, Room.SoundAt F N F.bound a → atPlace u x D M π T A.density a = H a.1 a.2)
    (hz : ∀ {w : Family}, Room.Proper F w → w.1 = 0 →
      ∀ g : Sphere, (∃ l : ℤ, g.2.val = F.period^l) → H w g = 0)
    (ha : Room.Ample F N F.bound) (hf : Fit F) (hp : Slot.Placement F (1/3))

open Motor (capped)

open Room (markSet mem_markSet fair_seams)
open Motor (plain measurable_seams seams)
open scoped Classical

variable [Fintype κ] [DiscreteMeasurableSpace κ] (w : Family)

local notation "A₀" => result D M π T u x
local notation "Pairs" => Fin F.ends.count × Fin F.ends.count

def seamAt (m : ℕ) : F.Quantity o (Family × Fin r) :=
  Symbol.sum (edgeAt A m) (plain F r) fun q => by
    change ((A.edgeTerm q).weight.pull (fun p => (p,m)) (measurable_id.prodMk measurable_const)) = _
    rw [A.edgeTerm_weight]
    rfl

theorem edges_form (i : Fin r) (W : Family → ℝ) :
    A.edges.form W (w,i) = ∑ n : markSet w, (seamAt A n.val).form W (w,i) := by
  have hs (n : ℕ) : seams ((w,i),n) = if n ∈ markSet w then 1 else 0 := by
    simp only [seams,mem_markSet]
  let E := Symbol.sum A.edgeTerm ((plain F r).pull Prod.fst measurable_fst) A.edgeTerm_weight
  exact count_form E (c := plain F r) rfl measurable_seams
    ((measurable_size F.ratio.val).comp measurable_fst) (fun t => size_pos _ t.1)
    (w,i) (fair_seams F w i) _ hs W

include hx h₀

theorem edges :
    A₀ A.edges w = ∑ n : markSet w, A₀ (seamAt A n.val) w :=
  count_result D M π T A.edges (markSet w)
    (fun n i => scalar o u x (seamAt A n) (w,i))
    (fun n _ i => analytic o u hx h₀ (seamAt A n) (w,i)) w
    (fun i z => edges_form A w i (chart o u x z))

include ha hf

local notation "Z₀" => word D M π o u x
local notation "K₀" => read o u x D M A.link'

set_option maxHeartbeats 1200000 in
theorem seam (hw : Room.Proper F w) {m : ℕ} (hm : IsMark w m) :
    let g := wing F w m
    let z (k : Bool) (i : Fin F.ends.count) := Z₀ (capped F k i (g k))
    let v (k : Bool) (i : Fin F.ends.count) := A₀ (A.side k i) (g k)
    A₀ (seamAt A m) w = ∑ q : Pairs,
      (-(z true q.1 * π (K₀ q) * v false q.2) +
       -(z false q.2 * π (K₀ q) * v true q.1) +
       z true q.1 * z false q.2 * A₀ A.linkRow q) := by
  intro g z v
  rw [seamAt,result_sum D M π T hx h₀,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Fin.sum_univ_three]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (edge_change D M π T A hx h₀ ha hf hw hm true q)
    (edge_change D M π T A hx h₀ ha hf hw hm false q))
    (edge_matrix D M π T A hx h₀ ha hf hw hm q)

set_option maxHeartbeats 900000 in
theorem response (hw : w.1 ≠ 0) :
    A₀ A.response w = A₀ A.answer (w,Motor.shelter F N w) +
      ∑ n : markSet w, A₀ (seamAt A n.val) w := by
  erw [Motor.response,result_sum D M π T hx h₀,Fintype.sum_bool,← edges D M π T A hx h₀ w]
  have hp (i : Fin r) := ha.response A hf hw i
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [← one_smul ℝ (A₀ A.answer _)]
    refine result_scale D M π T hx h₀ _ _ _ _ _ ?_
    exact fun i W => paid W _ _ _ _ _ (hp i).1
  rw [← one_smul ℝ (A₀ A.edges _)]
  refine result_scale D M π T hx h₀ _ _ _ _ _ ?_
  exact fun i W => paid W _ _ _ _ _ (hp i).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
