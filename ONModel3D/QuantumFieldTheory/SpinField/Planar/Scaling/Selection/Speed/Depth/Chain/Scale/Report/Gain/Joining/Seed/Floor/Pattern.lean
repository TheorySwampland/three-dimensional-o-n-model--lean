module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Floor.Change
import Mathlib.Tactic.Positivity

/-! Prescribe one symbol after another, always leaving the whole
exterior event fixed. The cardinality loss is absorbed into the
uniform one-symbol floor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Floor

open Finset MeasureTheory Filter Reference
open Meet.Reading (event measurable_event project)
open Recovery.Letter (Word)
open scoped Classical ENNReal symmDiff

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {i : Site} {a b : A} {c : ℝ} {D : Set (Site → A)}

omit [Fintype A] in
private theorem known (i : Site) (a : A) : MeasurableSet {x : Site → A | x i = a} :=
  (measurableSet_singleton a).preimage (measurable_pi_apply (X := fun _ : Site => A) i)

theorem Protected.swap_one (h : Protected p c) (hc : 0 ≤ c) (hD : MeasurableSet D)
    (hi : ∀ x ∈ D, flip i b a x ∈ D) :
    c*p.toMeasure.real (D ∩ {x | x i = b}) ≤ p.toMeasure.real (D ∩ {x | x i = a}) := by
  have hs : MeasurableSet {x : Site → A | x i = a} :=
    known i a
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) hc)
    (h.test hc i b a (hD.inter hs))
  rintro x ⟨hx,hb⟩
  change x i = b at hb
  exact ⟨hi x hx,by change flip i b a x i = a; simp [flip,hb]⟩

variable [Nonempty A]

theorem Protected.one (h : Protected p c) (hc : 0 ≤ c) (hD : MeasurableSet D)
    (hi : ∀ b, ∀ x ∈ D, flip i b a x ∈ D) :
    c/(Fintype.card A:ℝ)*p.toMeasure.real D ≤ p.toMeasure.real (D ∩ {x | x i = a}) := by
  have he : ∑ b : A, p.toMeasure.real (D ∩ {x | x i = b}) = p.toMeasure.real D := by
    have hp : (⋃ b ∈ (univ : Finset A), D ∩ {x | x i = b}) = D := by
      ext x
      simp
    have hd : Set.PairwiseDisjoint (↑(univ : Finset A))
        (fun b => D ∩ {x | x i = b}) := by
      intro b _ b' _ hb
      exact Set.disjoint_left.mpr fun x h h' => hb (Eq.trans (Eq.symm h.2) h'.2)
    rw [← measureReal_biUnion_finset hd (fun b _ => hD.inter
      (known i b)),hp]
  have hb := sum_le_card_nsmul univ (fun b => c*p.toMeasure.real (D ∩ {x | x i = b}))
    (p.toMeasure.real (D ∩ {x | x i = a})) (fun b _ => h.swap_one hc hD (hi b))
  rw [← mul_sum,he,nsmul_eq_mul,card_univ,mul_comm (Fintype.card A:ℝ)] at hb
  rwa [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]

private def pins (s : Finset Site) (z : Site → A) (D : Set (Site → A)) : Set (Site → A) :=
  D ∩ {x | ∀ i ∈ s, x i = z i}

omit [Nonempty A] [Fintype A] in
private theorem measurable_pins (s : Finset Site) (z : Site → A) (hD : MeasurableSet D) :
    MeasurableSet (pins s z D) := by
  refine hD.inter ?_
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    known i (z i)

private theorem Protected.pattern (h : Protected p c) (hc : 0 ≤ c)
    (hD : MeasurableSet D) (s : Finset Site) (z : Site → A)
    (hs : ∀ i ∈ s, ∀ b, ∀ x ∈ D, flip i b (z i) x ∈ D) :
    (c/(Fintype.card A:ℝ))^s.card*p.toMeasure.real D ≤ p.toMeasure.real (pins s z D) := by
  induction s using Finset.induction_on with
  | empty => simp [pins]
  | insert i s hi ih =>
    have hp (b : A) (x : Site → A) (hx : x ∈ pins s z D) : flip i b (z i) x ∈ pins s z D := by
      refine ⟨hs i (mem_insert_self _ _) b x hx.1,fun j hj => ?_⟩
      rw [flip,ite_eq_right (ne_of_mem_of_not_mem hj hi)]
      exact hx.2 j hj
    have he : pins (insert i s) z D = pins s z D ∩ {x | x i = z i} := by
      ext x
      simp [pins]
      tauto
    rw [card_insert_of_notMem hi,pow_succ',mul_assoc,he]
    exact (mul_le_mul_of_nonneg_left (ih fun j hj => hs j (mem_insert_of_mem hj))
      (by positivity)).trans (h.one hc (measurable_pins s z hD) hp)

theorem Protected.lower (h : Protected p c) (hc : 0 ≤ c) :
    Lower p (c/(Fintype.card A:ℝ)) := by
  intro s a B hB
  let z (i : Site) := if hi : i ∈ s then a ⟨i,hi⟩ else Classical.arbitrary A
  have hd : MeasurableSet (outside s B) :=
    hB.preimage (Measurable.of_eval fun _ => measurable_pi_apply _)
  have he : pins s z (outside s B) = cylinder (α := fun _ : Site => A) s {a} ∩ outside s B := by
    ext x
    rw [Set.mem_inter_iff,mem_cylinder,Set.mem_singleton_iff]
    constructor
    · intro hx
      exact ⟨funext fun i => (hx.2 i i.property).trans (dite_eq_left i.property),hx.1⟩
    · rintro ⟨hx,hb⟩
      exact ⟨hb,fun i hi => by rw [show z i = a ⟨i,hi⟩ by simp [z,hi]]; exact congrFun hx ⟨i,hi⟩⟩
  have hm (i : Site) (hi : i ∈ s) (b : A) (x : Site → A) (hx : x ∈ outside s B) :
      flip i b (z i) x ∈ outside s B := by
    have hr : (↑s : Set Site)ᶜ.domRestrict (flip i b (z i) x) = (↑s : Set Site)ᶜ.domRestrict x := by
      funext j
      exact ite_eq_right (show j.val ≠ i from fun h => j.property (h.symm ▸ hi))
    change (↑s : Set Site)ᶜ.domRestrict (flip i b (z i) x) ∈ B
    rw [hr]
    exact hx
  have hb := h.pattern hc hd s z hm
  rw [he] at hb
  apply (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
    (measure_ne_top _ _)).mp
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  exact hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Floor
end
