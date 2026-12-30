module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Pack.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Change
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Public labels and weak private reports. A label drawn independently
of the spins can be fixed in advance at every tile. A second report
which is close to private noise changes the local score only a little. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder

open MeasureTheory StatisticalMechanics
open Stress.Fixed.Construction.Mesh.Root
open Recovery.Letter (Sensor Word)
open Recovery.Letter.Sensor (rows likelihood_part integral_draw pair noise)
open Recovery.Letter.Change (free factor factor_pos)
open UniqueCFT.Report (Law)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {A B H : Type} [Fintype A] [Fintype B] [Fintype H] {c : Site} {L n : ℕ}

/-- The label is drawn from p, and the letter from the sensor with this label. -/
def labelled (p : Law H) (R : H → Sensor A c L) : Sensor (H × A) c L where
  read σ i := {
    mass := fun x => p.mass x.1 * ((R x.1).read σ i).mass x.2
    positive := fun x => mul_pos (p.positive _) (((R x.1).read σ i).positive _)
    total := by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum,((R _).read σ i).total,mul_one,p.total] }
  measurable i x := ((R x.1).measurable i x.2).const_mul _
  support i x _ _ h := congrArg (_ * ·) ((R x.1).support i x.2 h)

/-- The sensor with a fixed label at every tile. -/
def chosen (R : H → Sensor A c L) (h : Site → H) : Sensor A c L where
  read σ i := (R (h i)).read σ i
  measurable i := (R (h i)).measurable i
  support i := (R (h i)).support i

def fill (h₀ : H) (h : ↥(box n) → H) (i : Site) : H := if hi : i ∈ box n then h ⟨i,hi⟩ else h₀

omit [Fintype H] in
theorem fill_apply (h₀ : H) (h : ↥(box n) → H) (i : ↥(box n)) : fill h₀ h i.val = h i := by
  unfold fill
  rw [dite_eq_left i.property]

variable [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace H] [MeasurableSingletonClass A]
    [MeasurableSingletonClass B] [MeasurableSingletonClass H]

theorem labelled_average (p : Law H) (R : H → Sensor A c L) (h₀ : H) (v : Site) (σ : Ω) :
    (labelled p R).average n v σ =
      ∑ h : ↥(box n) → H, (∏ i, p.mass (h i)) * (chosen R (fill h₀ h)).average n v σ := by
  let e : Word (H × A) n ≃ Word H n × Word A n :=
    Equiv.arrowProdEquivProdArrow ↥(box n) (fun _ => H) (fun _ => A)
  unfold Sensor.average
  simp_rw [integral_draw]
  rw [← e.symm.sum_comp,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hw : (labelled p R).weight (e.symm (h,x)) σ =
      (∏ i, p.mass (h i)) * (chosen R (fill h₀ h)).weight x σ := by
    change (∏ i, p.mass (h i) * ((R (h i)).read σ i.val).mass (x i)) =
      _ * ∏ i, ((R (fill h₀ h i.val)).read σ i.val).mass (x i)
    simp_rw [fill_apply]
    exact Finset.prod_mul_distrib
  have he : (labelled p R).localError v (e.symm (h,x)) =
      (chosen R (fill h₀ h)).localError v x := by
    refine Recovery.Letter.Channel.mark_eq c L v _ _ 0 0
      (Finset.prod_pos (s := rows n v) fun i _ => p.positive (h i)) ?_
    intro σ
    rw [likelihood_part,likelihood_part,← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    change p.mass (h i) * ((R (h i)).read σ i.val).mass (x i) =
      _ * ((R (fill h₀ h i.val)).read σ i.val).mass (x i)
    rw [fill_apply]
  rw [hw,he,mul_assoc]

theorem labelled_everywhere (p : Law H) (R : H → Sensor A c L) {ε : ℝ}
    (h : ∀ g : Site → H, Everywhere (chosen R g) ε) : Everywhere (labelled p R) ε := by
  obtain ⟨h₀⟩ := p.nonempty
  intro n hn v hv
  simp_rw [labelled_average p R h₀]
  have hi (g : ↥(box n) → H) (_ : g ∈ Finset.univ) :=
    (((chosen R (fill h₀ g)).average_test n v).integrable (free c L v).toMeasure).const_mul
      (∏ i, p.mass (g i))
  rw [integral_finsetSum _ hi]
  simp_rw [integral_const_mul]
  have hs : (∑ g : ↥(box n) → H, ∏ i, p.mass (g i)) = 1 := (Law.array fun _ => p).total
  calc
    _ ≤ ∑ g : ↥(box n) → H, (∏ i, p.mass (g i)) * ε := Finset.sum_le_sum fun g _ =>
      mul_le_mul_of_nonneg_left (h (fill h₀ g) n hn v hv)
        (Finset.prod_nonneg fun i _ => (p.positive _).le)
    _ = ε := by rw [← Finset.sum_mul,hs,one_mul]

/-- The cost of a change of the letter laws, in every free reference box. -/
theorem everywhere_close {P Q : Sensor A c L} {δ ε : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ V, P.Close Q V δ) (hq : Everywhere Q ε) :
    Everywhere P (ε + factor * (((box 3).card : ℝ) * δ)) :=
  fun n hn => (h _).small hδ (hq n hn)

omit [MeasurableSpace A] [MeasurableSpace B] [MeasurableSingletonClass A]
  [MeasurableSingletonClass B] in
theorem pair_distance (P : Sensor A c L) (S T : Sensor B c L) (i : Site) (σ : Ω) :
    (P.pair S).distance (P.pair T) i σ = S.distance T i σ := by
  unfold Sensor.distance
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hm (a : A) : |((P.pair S).read σ i).mass (a,b) - ((P.pair T).read σ i).mass (a,b)| =
      (P.read σ i).mass a * |(S.read σ i).mass b - (T.read σ i).mass b| := by
    change |(P.read σ i).mass a * (S.read σ i).mass b - (P.read σ i).mass a * (T.read σ i).mass b| = _
    rw [← mul_sub,abs_mul,abs_of_pos ((P.read σ i).positive a)]
  simp_rw [hm]
  rw [← Finset.sum_mul,(P.read σ i).total,one_mul]

/-- Add a report which is nearly private noise. -/
theorem pair_weak {P : Sensor A c L} {S : Sensor B c L} {b : Law B} {δ ε : ℝ} (hδ : 0 ≤ δ)
    (hS : ∀ V, S.Close (noise b c L) V δ) (hp : Everywhere P ε) :
    Everywhere (P.pair S) (ε + factor * (((box 3).card : ℝ) * δ)) := by
  refine everywhere_close (Q := P.pair (noise b c L)) hδ (fun V v hv i hi => ?_)
    fun n hn => (hp n hn).noise b
  simp_rw [pair_distance]
  exact hS V v hv i hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder
end
