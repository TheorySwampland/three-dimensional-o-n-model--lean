module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Count
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Response

/-! Read the three raw contributions and expand the count of marked points. -/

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
    (hx : AnalyticAt ℝ x 0) (h₀ : x 0 = F.slice o u.width)
    (ha : Room.Ample F N F.bound) (hf : Fit F)

open scoped Classical
open Motor (points roots heavy)
open Finset

def pointSet (w : Family) := (range w.1).filter (IsPoint w)

theorem indexed {w : Family} {n : ℕ} : n ∈ pointSet w ↔ IsPoint w n := by
  rw [pointSet,mem_filter]
  exact ⟨And.right,fun h => ⟨mem_range.mpr h.1,h⟩⟩

def tipAt (w : Family) (n : ℕ) := root w (slot w (Nat.pair n 0))

variable [Fintype κ] [DiscreteMeasurableSpace κ] (p : Hulled)
include ha

set_option maxHeartbeats 700000 in
include hf in
theorem touches_form (hw : Room.Proper F p.1) (i : Fin r) (W : Family → ℝ) :
    A.touches.form W (p,i) = ∑ n : pointSet p.1, A.touch.form W (tipAt p.1 n.val,i) := by
  have hs (n : ℕ) : points ((p,i),n) = if n ∈ pointSet p.1 then 1 else 0 := by
    simp only [points,indexed]
  let E := F.scale (A.touch.pull roots Motor.measurable_roots)
    ((F.hulledRow r).pull Prod.fst measurable_fst) (fun _ => 1) measurable_const
  rw [Motor.touches]
  refine (count_form E (c := F.hulledRow r) rfl Motor.measurable_points
    ((measurable_size F.ratio.val).comp (measurable_fst.comp measurable_fst))
    (fun t => size_pos _ t.1.1) (p,i) (Room.fair_points F p.1 p.2 i) _ hs W).trans ?_
  refine sum_congr rfl fun n _ => ?_
  unfold E
  rw [paid,one_mul]
  · rfl
  exact ha.touch_price hf hw (indexed.mp n.property) p.2

local notation "A₀" => result D M π T u x

include hx h₀ hf in
theorem touches (hw : Room.Proper F p.1) :
    A₀ A.touches p = ∑ n : pointSet p.1, A₀ A.touch (tipAt p.1 n.val) :=
  count_result D M π T A.touches (pointSet p.1)
    (fun n i => scalar o u x A.touch (tipAt p.1 n,i))
    (fun n _ i => analytic o u hx h₀ A.touch (tipAt p.1 n,i)) p
    (fun i z => touches_form A ha hf p hw i (chart o u x z))

include hx h₀ in
set_option maxHeartbeats 700000 in
theorem raw : A₀ A.raw p = A₀ A.bulk p + A₀ A.touches p + A₀ A.away p := by
  have pay (E : F.Quantity o (Hulled × Fin r)) (hp : ∀ i,
      Weight.Pays E.weight (heavy F r) (fun _ => 1) F.bound (p,i)) :
      A₀ (F.scale E (heavy F r) (fun _ => 1) measurable_const) p = A₀ E p := by
    rw [← one_smul ℝ (A₀ E p)]
    exact result_scale D M π T hx h₀ _ _ _ _ 1 (fun i W => paid W _ _ _ _ _ (hp i))
  have hp (i : Fin r) := ha.raw A (p,i)
  erw [Motor.raw,result_sum D M π T hx h₀,Fin.sum_univ_three]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (pay A.bulk (fun i => (hp i).1)) (pay A.touches (fun i => (hp i).2.1)))
    (pay A.away (fun i => (hp i).2.2))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
