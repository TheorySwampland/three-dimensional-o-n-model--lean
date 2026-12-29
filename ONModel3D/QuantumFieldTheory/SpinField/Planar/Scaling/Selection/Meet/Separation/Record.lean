module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Separation.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Pair

/-! On the limiting two-layer law retain an outer word of initial
blocks and the full inner output. Their atom weights factor through
the initial law and the private inner transition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Separation

open MeasureTheory ProbabilityTheory
open Recovery.Layer.Band Recovery.Layer.Band.Tree
open Recovery.Letter (Sensor Word)
open UniqueCFT.Report (Law)
open scoped ProbabilityTheory Classical

variable {A H : Type} {r n N : ℕ}

def history (r N : ℕ) (x : Site → H) : Word (Word H r) N :=
  group H N r (window (box (combine N r)) x)

def remote (r n N : ℕ) (p : (Site → H) × (Site → A)) :=
  (word n Prod.snd p,extra n (history r N p.1))

theorem restrict_history (hn : n ≤ N) (x : Site → H) :
    extract hn (history r N x) = history r n x := rfl

variable [Fintype H] [MeasurableSpace H] [MeasurableSingletonClass H]

theorem measurable_history (r N : ℕ) : Measurable (history (H := H) r N) :=
  (measurable_of_finite (group H N r)).comp (measurable_window _)

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

omit [Fintype A] [MeasurableSingletonClass A] in
theorem measurable_remote (r n N : ℕ) : Measurable (remote (H := H) (A := A) r n N) :=
  (word_measurable n measurable_snd).prodMk
    ((measurable_of_finite (extra n)).comp ((measurable_history _ _).comp measurable_fst))

variable (K : Site → Word H r → Law A) (q : Measure (Site → H))

def transition (h : Word (Word H r) n) : Law (Word A n) :=
  Law.array fun i => K i.val (h i)

def origin (q : Measure (Site → H)) (w : Word (Word H r) N) :=
  q.real {x | window (box (combine N r)) x = (group H N r).symm w}

theorem joint_mass [IsProbabilityMeasure q] (hn : n ≤ N) (w : Word (Word H r) N) (y : Word A n) :
    (pair K q).real {p | history r N p.1 = w ∧ word n Prod.snd p = y} =
      origin q w * (transition K (extract hn w)).mass y := by
  let D := {x : Site → H | history r N x = w}
  let T := (window (box n)) ⁻¹' {y}
  have hD : MeasurableSet D := measurable_history _ _ (measurableSet_singleton _)
  have hT : MeasurableSet T := measurable_window _ (measurableSet_singleton _)
  have he : q.real D = origin q w := by
    unfold D history origin
    exact congrArg q.real (Set.ext fun _ => (group H N r).eq_symm_apply.symm)
  have h : (∫⁻ x in D, channel K x T ∂q) =
      ENNReal.ofReal ((transition K (extract hn w)).mass y) * q D := by
    rw [← setLIntegral_const]
    refine setLIntegral_congr_fun hD fun x hx => ?_
    have hh : extract hn w = history r n x :=
      (congrArg (extract hn) (show history r N x = w from hx).symm).trans (restrict_history hn x)
    rw [hh]
    exact distribute_word K x y
  change (q ⊗ₘ channel K).real (D ×ˢ T) = _
  rw [measureReal_def,Measure.compProd_apply_prod hD hT,h,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ((transition K _).positive _).le,mul_comm,← he]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Separation
