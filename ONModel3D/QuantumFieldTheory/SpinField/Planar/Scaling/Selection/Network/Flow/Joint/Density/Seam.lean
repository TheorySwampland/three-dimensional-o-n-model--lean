module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Side
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Switch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Response
import Mathlib.Tactic.NormNum

/-! Read the two changes of closed sides and the derivative of the dual matrix. -/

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

def wing (F : Frame κ) (w : Family) (m : ℕ) (k : Bool) : Hulled :=
  let g := markSphere F.ratio w m
  (cond k (innerPart F.ratio.val g w) (outerPart F.ratio.val F.ratio.property g w),g)

variable [Fintype κ] [DiscreteMeasurableSpace κ]
    {w : Family} {m : ℕ} (hw : Room.Proper F w) (hm : IsMark w m)

local notation "A₀" => result D M π T u x
local notation "Z₀" => word D M π o u x
local notation "S₀" => wing F w m
local notation "K₀" => read o u x D M A.link'
local notation "Pairs" => Fin F.ends.count × Fin F.ends.count

def edgeAt (m : ℕ) (q : Pairs × Fin 3) :=
  (A.edgeTerm q).pull (fun p : Family × Fin r => (p,m)) (measurable_id.prodMk measurable_const)

include hx h₀ ha hf hw hm

set_option maxHeartbeats 1000000 in
theorem edge_change (k : Bool) (q : Pairs) :
    A₀ (edgeAt A m (q,cond k 0 1)) w =
      -((Z₀ (capped F k (cond k q.1 q.2) (S₀ k)) * π (K₀ q)) * A₀ (A.side (!k) (cond k q.2 q.1)) (S₀ (!k))) := by
  have hg := Mark.datum_analytic o u hx (capped F k (cond k q.1 q.2) (S₀ k))
  have hk := analytic o u hx h₀ A.link' q
  refine Eq.trans (result_product D M π T hx h₀ (edgeAt A m (q,cond k 0 1)) w
    (A.side (!k) (cond k q.2 q.1)) (S₀ (!k)) (-1) (hg.mul hk) ?_) ?_
  · intro i z
    let W := chart o u x z
    change (A.edgeTerm (q,cond k 0 1)).form W ((w,i),m) =
      -1 * ((W (capped F k (cond k q.1 q.2) (S₀ k)) * A.link'.form W q) *
        (A.side (!k) (cond k q.2 q.1)).form W (S₀ (!k),i))
    let U := (Motor.shut o k (cond k q.1 q.2)).form W (S₀ k)
    let V := (A.side (!k) (cond k q.2 q.1)).form W (S₀ (!k),i)
    calc
      _ = -1 * ((U * V) * A.link'.form W q) := by
        cases k
        · rw [Motor.edgeTerm]
          exact paid W _ _ _ _ _ (ha.edge_price hf hw hm i false (show |(-1:ℝ)| ≤ 1 by norm_num))
        rw [Motor.edgeTerm]
        exact paid W _ _ _ _ _ (ha.edge_price hf hw hm i true (show |(-1:ℝ)| ≤ 1 by norm_num))
      _ = _ := by
        unfold U V
        rw [shut ha hf,mul_right_comm]
  rw [neg_one_smul ℝ]
  change -(π (sample D M (fun z => Mark.datum o u x (capped F k (cond k q.1 q.2) (S₀ k)) z *
    scalar o u x A.link' q z)) * _) = _
  rw [sample_mul D M hg hk,map_mul]
  rfl

set_option maxHeartbeats 800000 in
theorem edge_matrix (q : Pairs) :
    A₀ (edgeAt A m (q,2)) w =
      Z₀ (capped F true q.1 (S₀ true)) * Z₀ (capped F false q.2 (S₀ false)) *
        A₀ A.linkRow q := by
  have hg := Mark.datum_analytic o u hx (capped F true q.1 (S₀ true))
  have hk := Mark.datum_analytic o u hx (capped F false q.2 (S₀ false))
  refine Eq.trans (result_product D M π T hx h₀ (edgeAt A m (q,2)) w A.linkRow q 1
    (hg.mul hk) ?_) ?_
  · intro i z
    let W := chart o u x z
    change (A.edgeTerm (q,2)).form W ((w,i),m) = _
    rw [Motor.edgeTerm,paid]
    · change 1 * (((Motor.shut o true q.1).form W (S₀ true) *
        (Motor.shut o false q.2).form W (S₀ false)) * A.linkRow.form W (q,i)) = _
      rw [shut ha hf,shut ha hf]
      rfl
    exact ha.edge_price hf hw hm i true (show |(1:ℝ)| ≤ 1 from abs_one.le)
  rw [one_smul]
  change π (sample D M (fun z => Mark.datum o u x (capped F true q.1 (S₀ true)) z *
    Mark.datum o u x (capped F false q.2 (S₀ false)) z)) * _ = _
  rw [sample_mul D M hg hk,map_mul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
