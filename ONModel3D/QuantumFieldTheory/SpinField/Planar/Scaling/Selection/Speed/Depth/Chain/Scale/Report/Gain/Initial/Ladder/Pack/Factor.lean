module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Moved
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Tag.Noise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! A report which determines a second report and is independent of the
spins given this second report has the same local score. The two alphabets
may be related by different maps at different tiles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder

open MeasureTheory StatisticalMechanics
open Stress.Fixed.Construction.Mesh.Root
open Recovery.Letter (Sensor Word)
open Recovery.Letter.Sensor (rows likelihood_part integral_draw)
open UniqueCFT.Report (Law)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {A C : Type} [Fintype A] [Fintype C] {c : Site} {L n : ℕ}

/-- P is a function of the letter of Q, and the rest of this letter is
private noise with law w. -/
structure Reads (P : Sensor A c L) (Q : Sensor C c L) (φ : Site → C → A) (w : Site → C → ℝ) :
    Prop where
  positive : ∀ i x, 0 < w i x
  total : ∀ i a, (∑ x, if φ i x = a then w i x else 0) = 1
  mass : ∀ σ i x, (Q.read σ i).mass x = (P.read σ i).mass (φ i x) * w i x

variable {P : Sensor A c L} {Q : Sensor C c L} {φ : Site → C → A} {w : Site → C → ℝ}

theorem Reads.error (h : Reads P Q φ w) (v : Site) (y : Word C n) :
    Q.localError v y = P.localError v fun i => φ i.val (y i) := by
  refine Recovery.Letter.Channel.mark_eq c L v _ _ 0 0
    (Finset.prod_pos (s := rows n v) fun i _ => h.positive i.val (y i)) ?_
  intro σ
  rw [likelihood_part,likelihood_part]
  simp only [h.mass,Finset.prod_mul_distrib]
  exact mul_comm _ _

variable [MeasurableSpace A] [MeasurableSpace C] [MeasurableSingletonClass A]
    [MeasurableSingletonClass C]

theorem Reads.average (h : Reads P Q φ w) (n : ℕ) (v : Site) :
    Q.average n v = P.average n v := by
  funext σ
  unfold Sensor.average
  rw [integral_draw,integral_draw]
  let f (x : Word A n) (y : Word C n) : ℝ :=
    ∏ i, if φ i.val (y i) = x i then w i.val (y i) else 0
  have hf (y : Word C n) : Q.weight y σ * Q.localError v y σ =
      ∑ x, P.weight x σ * P.localError v x σ * f x y := by
    rw [Finset.sum_eq_single (fun i => φ i.val (y i))]
    · have hq : Q.weight y σ = P.weight (fun i => φ i.val (y i)) σ * f (fun i => φ i.val (y i)) y := by
        simp only [f,ite_true]
        change (∏ i, (Q.read σ i.val).mass (y i)) = (∏ i, (P.read σ i.val).mass (φ i.val (y i))) * _
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => h.mass σ i.val (y i)
      rw [hq,h.error]
      ring
    · intro x _ hx
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
      have hz : f x y = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi.symm)
      rw [hz,mul_zero]
    · exact fun hn => (hn (Finset.mem_univ _)).elim
  simp_rw [hf]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.mul_sum]
  have ht : (∑ y, f x y) = 1 := by
    have hp := Finset.prod_univ_sum (fun _ : ↥(box n) => (Finset.univ : Finset C))
      fun i y => if φ i.val y = x i then w i.val y else 0
    rw [Fintype.piFinset_univ] at hp
    exact hp.symm.trans (Finset.prod_eq_one fun i _ => h.total i.val (x i))
  rw [ht,mul_one]

theorem Reads.small (h : Reads P Q φ w) {V : Finset Site} {ε : ℝ} (hp : P.Small n V ε) :
    Q.Small n V ε := by
  intro v hv
  rw [h.average]
  exact hp v hv

theorem Reads.everywhere (h : Reads P Q φ w) {ε : ℝ} (hp : Everywhere P ε) : Everywhere Q ε :=
  fun n hn => h.small (hp n hn)

theorem Reads.back (h : Reads P Q φ w) {ε : ℝ} (hq : Everywhere Q ε) : Everywhere P ε := by
  intro n hn v hv
  rw [← h.average]
  exact hq n hn v hv

omit [MeasurableSpace A] [MeasurableSpace C] [MeasurableSingletonClass A]
  [MeasurableSingletonClass C] in
/-- A change of names of the letters, possibly different at every tile. -/
theorem reads_of_equiv (e : Site → C ≃ A)
    (h : ∀ σ i x, (Q.read σ i).mass x = (P.read σ i).mass (e i x)) :
    Reads P Q (fun i => e i) fun _ _ => 1 := by
  refine ⟨fun _ _ => one_pos,fun i a => ?_,fun σ i x => (h σ i x).trans (mul_one _).symm⟩
  rw [Finset.sum_eq_single ((e i).symm a)]
  · rw [ite_eq_left ((e i).apply_symm_apply a)]
  · exact fun x _ hx => ite_eq_right fun he => hx ((e i).eq_symm_apply.mpr he)
  · exact fun hn => (hn (Finset.mem_univ _)).elim

/-- Adding private noise, with a law depending on the letter. -/
def extend {B : Type} [Fintype B] (P : Sensor A c L) (κ : Site → A → Law B) :
    Sensor (A × B) c L where
  read σ i := {
    mass := fun x => (P.read σ i).mass x.1 * (κ i x.1).mass x.2
    positive := fun x => mul_pos ((P.read σ i).positive _) ((κ i x.1).positive _)
    total := by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum,(κ i _).total,mul_one,(P.read σ i).total] }
  measurable i x := (P.measurable i x.1).mul_const _
  support i x _ _ h := congrArg (· * _) (P.support i x.1 h)

omit [MeasurableSpace A] [MeasurableSpace C] [MeasurableSingletonClass A]
  [MeasurableSingletonClass C] [Fintype C] in
theorem extend_reads {B : Type} [Fintype B] (P : Sensor A c L) (κ : Site → A → Law B) :
    Reads P (extend P κ) (fun _ => Prod.fst) fun i x => (κ i x.1).mass x.2 := by
  refine ⟨fun i x => (κ i x.1).positive _,fun i a => ?_,fun _ _ _ => rfl⟩
  rw [Fintype.sum_prod_type,Finset.sum_eq_single a]
  · simp only [ite_true]
    exact (κ i a).total
  · exact fun x _ hx => Finset.sum_eq_zero fun b _ => ite_eq_right hx
  · exact fun hn => (hn (Finset.mem_univ _)).elim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder
end
