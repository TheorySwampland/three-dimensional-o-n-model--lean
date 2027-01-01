module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Gate

/-! In a blocked insertion only one side of each closed pair
contains the new point. The other side contributes its ordinary
scalar reading. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open Flow.Room (Opening tag)
open Flow.Frame (Place)
open scoped Classical

variable {κ : Type} {F : Frame κ} {o : F.Tables} {r : ℕ}
    {E₀ : F.Quantity o (Place r)} (K : F.Quantity o (Fin F.ends.count × Fin F.ends.count))
    (hk : K.weight = Weight.one) (W : Family → ℝ)
    {a : Family × Sphere} (j : Fin r) (n : ℕ)
    {P : Family × Sphere → Prop} (he : E₀.weight = F.placed r) (ha : tag a ∈ F.blocked)
    (hp : Opening F F.bound P a) {k : Bool} (hi : tag a ∈ cond k F.interior F.interiorᶜ)

private theorem inactive {k l : Bool} (h : tag a ∈ cond k F.interior F.interiorᶜ)
    (hl : l ≠ k) : (a.1,a.2,j) ∉ cond l F.interior F.interiorᶜ := by
  cases k <;> cases l
  · exact (hl rfl).elim
  · exact h
  · exact fun hn => hn h
  · exact (hl rfl).elim

include he ha hp hi in
set_option maxHeartbeats 900000 in
theorem pair_form (q : Fin F.ends.count × Fin F.ends.count) :
    (∑ l, (F.openTerm E₀ (F.opened E₀ K hk n) K hk (some (some (q,l)))).form W
      (a.1,a.2,j)) =
    -((F.opened E₀ K hk n).form W (F.closed (cond k q.1 q.2) k (tag a),a.2,j) *
      W (F.closed (cond k q.2 q.1) (!k) (tag a)) * K.form W q) := by
  let b : Place r := (a.1,a.2,j)
  have hb : b ∈ F.blocked ∩ cond k F.interior F.interiorᶜ := by
    refine ⟨ha,?_⟩
    cases k <;> exact hi
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
  · rw [Frame.openTerm,paid]
    · rw [Set.indicator_of_mem hb,Pi.neg_apply,Pi.one_apply,neg_one_mul]
      cases k <;> rfl
    unfold Weight.Pays
    rw [Set.indicator_of_mem hb,Pi.neg_apply,Pi.one_apply]
    have hw := opened_weight he K hk n
    let E := F.opened E₀ K hk n
    have heq (v : Place r) : E.weight.amp v = F.diagram.amp (pad v.1 v.2.1) := by
      unfold E
      rw [hw]
      rfl
    have hs (v : Place r) : E.weight.size v = F.diagram.size (pad v.1 v.2.1) := by
      unfold E
      rw [hw]
      rfl
    let v : Place r := (F.closed (cond k q.1 q.2) k b,b.2)
    let w := F.closed (cond k q.2 q.1) (!k) b
    change |-1| * (E.weight.amp v * F.diagram.amp w) *
      Real.exp (max 0 (E.weight.size v + F.diagram.size w - (F.placed r).size b)) ≤
        F.bound * (F.placed r).amp b
    rw [heq,hs]
    have h := hp.splitPrice (cond k q.1 q.2) (cond k q.2 q.1) k hi
    cases k <;> exact h
  intro l _ hl
  rw [Frame.openTerm]
  apply disabled
  apply Set.indicator_of_notMem
  exact fun hh => inactive j hi hl hh.2

include he ha hp hi in
theorem blocked_form :
    (F.opened E₀ K hk (n+1)).form W (a.1,a.2,j) =
      (F.opened E₀ K hk n).form W ((F.dropped (tag a)).1,a.2,j) -
      ∑ q : Fin F.ends.count × Fin F.ends.count,
        (F.opened E₀ K hk n).form W (F.closed (cond k q.1 q.2) k (tag a),a.2,j) *
          W (F.closed (cond k q.2 q.1) (!k) (tag a)) * K.form W q := by
  let E := F.opened E₀ K hk n
  let b : Place r := (a.1,a.2,j)
  change (∑ i, (F.openTerm E₀ E K hk i).form W b) = _
  have h₀ : (F.openTerm E₀ E K hk none).form W b = 0 := by
    rw [Frame.openTerm]
    apply disabled
    apply Set.indicator_of_notMem
    exact fun h => h ha
  rw [Fintype.sum_option,Fintype.sum_option,Fintype.sum_prod_type,h₀,zero_add,
    sub_eq_add_neg,← Finset.sum_neg_distrib]
  exact congrArg₂ (· + ·) (dropped K hk W j n he ha hp)
    (Finset.sum_congr rfl fun q _ => pair_form K hk W j n he ha hp hi q)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
