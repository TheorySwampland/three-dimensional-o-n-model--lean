module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Insert

/-! Sample the two factors of each closing and the dual coefficient
at the opening, then combine the insertion directions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open Letter.Period Letter.Period.Magnetic.Germ
open Flow.Room (Opening tag)
open Mark (Trace datum datum_analytic)
open Flow.Frame (Place)

variable {J : Type} [CommRing J] [Algebra ℝ J]
variable {κ : Type} {F : Frame κ} {o : F.Tables} {r : ℕ}
    {E₀ : F.Quantity o (Place r)} (K : F.Quantity o (Fin F.ends.count × Fin F.ends.count))
    (hk : K.weight = Weight.one) {u : Wide} {x : (Fin r → ℝ) → Table.Map F.Tone}
    (hx : AnalyticAt ℝ x 0) (h₀ : x 0 = F.slice o u.width)
    (Z : Fin r → MvPowerSeries (Fin r) ℝ) (M : ℕ)
    (π : Reading (Separated.Quotient Z M) J) (T : Fin r → J)
    {a : Family × Sphere} (n : ℕ)
    {P : Family × Sphere → Prop} (he : E₀.weight = F.placed r) (ha : tag a ∈ F.blocked)
    (hp : Opening F F.bound P a) {k : Bool} (hi : tag a ∈ cond k F.interior F.interiorᶜ)

local notation "R₀" => Trace.diagram (Trace.jet Z M) o u x

include hx h₀ he ha hp hi in
set_option maxHeartbeats 900000 in
theorem branch_sample (j : Fin r) :
    read o u x Z M (F.opened E₀ K hk (n+1)) (a.1,a.2,j) =
      read o u x Z M (F.opened E₀ K hk n) ((F.dropped (tag a)).1,a.2,j) -
      ∑ q : Fin F.ends.count × Fin F.ends.count,
        read o u x Z M (F.opened E₀ K hk n) (F.closed (cond k q.1 q.2) k (tag a),a.2,j) *
          R₀ (F.closed (cond k q.2 q.1) (!k) (tag a)) * read o u x Z M K q := by
  let E := F.opened E₀ K hk n
  let v := scalar o u x E ((F.dropped (tag a)).1,a.2,j)
  let w (q : Fin F.ends.count × Fin F.ends.count) :=
    scalar o u x E (F.closed (cond k q.1 q.2) k (tag a),a.2,j)
  let b (q : Fin F.ends.count × Fin F.ends.count) :=
    datum o u x (F.closed (cond k q.2 q.1) (!k) (tag a))
  let c q := scalar o u x K q
  have hv : AnalyticAt ℝ v 0 := analytic o u hx h₀ _ _
  have hw (q) : AnalyticAt ℝ (w q) 0 := analytic o u hx h₀ _ _
  have hb (q) : AnalyticAt ℝ (b q) 0 := datum_analytic o u hx _
  have hc (q) : AnalyticAt ℝ (c q) 0 := analytic o u hx h₀ _ _
  let g q z := w q z * b q z * c q z
  have hg (q) : AnalyticAt ℝ (g q) 0 := ((hw q).mul (hb q)).mul (hc q)
  have ht : AnalyticAt ℝ (fun z => ∑ q, g q z) 0 := Finset.analyticAt_fun_sum _ fun i _ => hg i
  have hf : scalar o u x (F.opened E₀ K hk (n+1)) (a.1,a.2,j) =
      fun z => v z - ∑ q, g q z := funext fun z =>
    blocked_form K hk (chart o u x z) j n he ha hp hi
  rw [read,hf,Slot.Grid.sub Z M hv ht,sample_sum Z M hg]
  refine congrArg (sample Z M v - ·) (Finset.sum_congr rfl fun i _ => ?_)
  exact (sample_mul Z M ((hw i).mul (hb i)) (hc i)).trans
    (congrArg (· * sample Z M (c i)) (sample_mul Z M (hw i) (hb i)))

include hx h₀ he ha hp hi in
theorem branch :
    atPlace u x Z M π T (F.opened E₀ K hk (n+1)) a =
      atPlace u x Z M π T (F.opened E₀ K hk n) ((F.dropped (tag a)).1,a.2) -
      ∑ q : Fin F.ends.count × Fin F.ends.count,
        π (read o u x Z M K q) * π (R₀ (F.closed (cond k q.2 q.1) (!k) (tag a))) *
          atPlace u x Z M π T (F.opened E₀ K hk n) (F.closed (cond k q.1 q.2) k (tag a),a.2) := by
  unfold atPlace
  simp only [branch_sample K hk hx h₀ Z M n he ha hp hi]
  exact split_row (R := Separated.Quotient Z M) (J := J) π T _ (fun (q : Fin F.ends.count × Fin F.ends.count) j =>
    read o u x Z M (F.opened E₀ K hk n) (F.closed (cond k q.1 q.2) k (tag a),a.2,j)) (fun q => R₀ (F.closed (cond k q.2 q.1) (!k) (tag a))) (read o u x Z M K)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
