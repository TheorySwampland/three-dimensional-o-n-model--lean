module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport.Near
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Tape
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Retarget

/-! A change of one factor costs exactly its own total variation.
The accumulated bound counts sites and does not count words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection

open Finset Carrier.Balance
open UniqueCFT.Report (Law)
open Joining.Transport (Near)

section

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] {ε : ℝ}

theorem array_site (p q : I → Law X) (i : I) (h : ∀ j, j ≠ i → p j = q j) :
    ∑ y, |(Law.array p).mass y - (Law.array q).mass y| =
      ∑ b, |(p i).mass b - (q i).mass b| := by
  let w (j : I) (b : X) := if j = i then |(p i).mass b - (q i).mass b| else (p j).mass b
  have he (y : I → X) :
      |(Law.array p).mass y - (Law.array q).mass y| = ∏ j, w j (y j) := by
    let t := ∏ j ∈ univ.erase i, (p j).mass (y j)
    have ht : 0 ≤ t := prod_nonneg fun j _ => ((p j).positive _).le
    have hq : ∏ j ∈ univ.erase i, (q j).mass (y j) = t := by
      exact prod_congr rfl fun j hj => by rw [h j (mem_erase.mp hj).1]
    have hw : ∏ j ∈ univ.erase i, w j (y j) = t :=
      prod_congr rfl fun _ hj => ite_eq_right (mem_erase.mp hj).1
    change |(∏ j, (p j).mass (y j)) - ∏ j, (q j).mass (y j)| = _
    rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (fun j => (q j).mass (y j))
      (mem_univ i),← mul_prod_erase _ (fun j => w j (y j)) (mem_univ i),hq,hw,← sub_mul,
      abs_mul,abs_of_nonneg ht]
    simp only [w,ite_true]
  simp_rw [he]
  rw [← Fintype.prod_sum w,prod_eq_single i]
  · simp only [w,ite_true]
  · intro j _ hj
    simpa only [w,ite_eq_right hj] using (p j).total
  · exact fun h => (h (mem_univ _)).elim

theorem array_diff {p q : I → Law X} (hk : ∀ i, ∑ b, |(p i).mass b - (q i).mass b| ≤ ε) :
    ∑ y, |(Law.array p).mass y - (Law.array q).mass y| ≤ Fintype.card I * ε := by
  suffices ∀ s : Finset I, (∀ i ∉ s, p i = q i) →
      ∑ y, |(Law.array p).mass y - (Law.array q).mass y| ≤ s.card * ε from
    this univ (fun i hi => (hi (mem_univ _)).elim)
  intro s
  induction s using Finset.induction_on generalizing p with
  | empty =>
    intro he
    rw [show p = q from funext fun i => he i (notMem_empty i)]
    simp
  | @insert i s hi ih =>
    intro he
    let v := Function.update p i (q i)
    have hv (j : I) (hj : j ≠ i) : p j = v j := (Function.update_of_ne hj _ _).symm
    have hu : v i = q i := Function.update_self ..
    have hs := ih (p := v) (fun j => by
      by_cases hj : j = i
      · subst j
        rw [hu]
        simpa using (hk i).trans' (show (0:ℝ) ≤ _ from sum_nonneg fun _ _ => abs_nonneg _)
      · rw [← hv j hj]
        exact hk j) (fun j hj => by
          by_cases hj' : j = i
          · subst j
            exact hu
          rw [← hv j hj']
          exact he j (by simp [hj,hj']))
    refine (sum_le_sum fun y _ => abs_sub_le _ ((Law.array v).mass y) _).trans ?_
    rw [sum_add_distrib,array_site p v i hv,hu,card_insert_of_notMem hi,Nat.cast_add,
      Nat.cast_one,add_mul,one_mul,add_comm ((s.card:ℝ) * ε)]
    exact add_le_add (hk i) hs

end

/-! Total variation on a complete record. The correction multiplies
all the private states with a given output by the same ratio. -/

section

open scoped Classical

variable {F C : Type} [Fintype F] [Fintype C] {V : Finset Site}
    {p q : Law (↥V → F)} {K J : F → Law C} {δ ε : ℝ}

theorem tape_near (h : Near p q δ) (hk : ∀ w, ∑ u, |(K w).mass u - (J w).mass u| ≤ ε) :
    Near (tape p K) (tape q J) (δ + V.card*ε) := by
  intro B g hB hg
  let f (x : ↥V → F) (y : ↥V → C) := g (weave x y)
  have he (x : ↥V → F) : Near (batch K x) (batch J x) (V.card*ε) := by
    apply Near.of_sum
    simpa only [Fintype.card_coe,batch] using!
      array_diff (p := fun i => K (x i)) (q := fun i => J (x i)) (fun i => hk (x i))
  rw [tape_mean,tape_mean,mul_add]
  refine (abs_sub_le _ (q.mean fun x => (batch K x).mean (f x)) _).trans
    (add_le_add (h hB fun x => Law.abs_mean_bound _ fun _ => hg _) ?_)
  rw [← Law.mean_sub]
  exact Law.abs_mean_bound _ fun x => he x hB fun _ => hg _

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F]
    [Nonempty C] [MeasurableSpace C] [MeasurableSingletonClass C]
    {r : Carrier.Tier.Route A F} {G : Book F C} {b : C → A}

theorem retarget_distance (t : Carrier.Balance.Track A r K b G) (H : F → Law A) (w : F) :
    ∑ u, |(History.retarget t H w).mass u - (K w).mass u| =
      ∑ a, |(H w).mass a - (r.kernel w).mass a| := by
  have he := t.channel w fun a => |(H w).mass a / (r.kernel w).mass a - 1|
  simp only [Law.mean,Function.comp_apply] at he
  refine Eq.trans ?_ (he.trans ?_)
  · refine sum_congr rfl fun u _ => ?_
    conv_rhs => lhs; rw [← abs_of_pos ((K w).positive u)]
    rw [← abs_mul,mul_sub,mul_one]
    rfl
  · refine sum_congr rfl fun a _ => ?_
    conv_lhs => lhs; rw [← abs_of_pos ((r.kernel w).positive a)]
    rw [← abs_mul,mul_sub,mul_one,mul_div_cancel₀ _ ((r.kernel w).positive a).ne']

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection
end
