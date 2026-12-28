module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd.Zero
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd.Free.Schedule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Gate.Free

/-! Move a group of labels through a single active layer.
The balanced group contributes its independent word at zero
vertical field. Excess negative charge has no such term. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd

namespace Through
open Collision Collision.Replica Collision.Replica.Gate
open Collision.Replica.Free (Dose Legs)
open Filter NonGaussian NonGaussian.Bridge

variable {X Y : List Site}
variable {ν : State} {v : Dose} {a b : Site → ℝ} {S : Site → Site → Prop}
    {d : ℕ} {r A B : ℝ} {P N : Legs}

theorem restrict (ha : Access (Replica.Free.edge ν) ⇑|v| a b S d r A B P N X Y)
    (hν : Active ν) (Λ : Finset Site) :
    Access (response (Odd.Free.graphOf hν Λ) 1) |Replica.Free.field Λ v| (fun x => a x.val) (fun x => b x.val)
      (fun x y => S x.val y.val) d r A B (Replica.Free.trim Λ P) (Replica.Free.trim Λ N) (trim Λ X) (trim Λ Y) where
  hr := ha.hr
  hA := ha.hA
  hB := ha.hB
  lenP := (Nat.add_le_add (Replica.Free.trim_length Λ P) (trim_length_le Λ X)).trans ha.lenP
  lenN := (Nat.add_le_add (Replica.Free.trim_length Λ N) (trim_length_le Λ Y)).trans ha.lenN
  allowed := by
    have h := Replica.Free.allowed_restrict (v := |v|) ha.allowed Λ
    rw [trim_join,trim_join,Replica.Free.field_abs] at h
    exact h
  plus x hx := ha.plus _ (trim_mem hx)
  minus x hx := ha.minus _ (trim_mem hx)
  leg i hi hl j hj := (Odd.Free.response_le_edge hν i.2 j).trans
    (ha.leg _ (Replica.Free.trim_mem hi) hl _ (trim_mem hj))
  field i hi j hj := (Odd.Free.response_le_edge hν i j).trans
    (ha.field i.val hi _ (trim_mem hj))

variable {L : ℝ}

theorem unit_eq (hν : Active ν) (X Y : List Site) :
    Replica.Free.physical ν 0 (pack X) (pack Y) = (siteMoment ν X Y).re := by
  rw [physical_zero hν]
  have ht (l : List Site) : tags true (pack l) = l ∧ tags false (pack l) = [] := by
    induction l with
    | nil => exact ⟨rfl,rfl⟩
    | cons x l ih =>
      simp_all [tags,Gate.pack]
  rw [(ht X).1,(ht Y).1,(ht X).2,(ht Y).2]
  simp [siteMoment]

theorem free_neutral (hν : Active ν)
    (h : Replica.Free.Schedule ν |v| 0 a b L 0 S)
    (ha : Access (Replica.Free.edge ν) ⇑|v| a b S d r A B P N X Y)
    (hb : Access (Replica.Free.edge ν) ⇑|v| a b S d r A B P N Y X)
    (he : X.length = Y.length) :
    |Replica.Free.physical ν v (P ++ pack X) (N ++ pack Y) -
      Replica.Free.physical ν v P N * (siteMoment ν X Y).re| ≤
      Replica.Free.mass ν |v| * (2 * cost d (3*L) r A B X.length Y.length) * Probe.load a b P N := by
  rw [← unit_eq hν X Y]
  refine le_of_tendsto_of_tendsto
    ((Odd.Free.tendsto_physical hν v _ _).sub ((Odd.Free.tendsto_physical hν v P N).mul
      (Odd.Free.tendsto_physical hν 0 (pack X) (pack Y)))).abs
    (((Odd.Free.tendsto_mass hν |v|).mul_const (2 * cost d (3*L) r A B X.length Y.length)).mul_const
      (Probe.load a b P N)) ?_
  filter_upwards [Replica.Free.inside_eventually P, Replica.Free.inside_eventually N,
    trim_length_eventually X, trim_length_eventually Y] with Λ hp hn hx hy
  have hs := Odd.Free.Schedule.restrict h hν (abs_nonneg _) le_rfl Λ
  rw [Replica.Free.field_abs,Replica.Free.field_zero] at hs
  have hh := finite_neutral hs (restrict ha hν Λ) (restrict hb hν Λ) (by rw [hx,hy,he])
  rw [hx,hy,Replica.Free.load_trim a b hp hn] at hh
  simpa only [trim_join,trim_pack,Replica.Free.field_zero,Replica.Free.field_abs] using hh

theorem free_excess (hν : Active ν)
    (h : Replica.Free.Schedule ν |v| 0 a b L 0 S)
    (ha : Access (Replica.Free.edge ν) ⇑|v| a b S d r A B P N X Y)
    (he : X.length < Y.length) :
    |Replica.Free.physical ν v (P ++ pack X) (N ++ pack Y)| ≤
      Replica.Free.mass ν |v| * cost d (3*L) r A B X.length Y.length * Probe.load a b P N := by
  refine le_of_tendsto_of_tendsto (Odd.Free.tendsto_physical hν v _ _).abs
    (((Odd.Free.tendsto_mass hν |v|).mul_const (cost d (3*L) r A B X.length Y.length)).mul_const
      (Probe.load a b P N)) ?_
  filter_upwards [Replica.Free.inside_eventually P, Replica.Free.inside_eventually N,
    trim_length_eventually X, trim_length_eventually Y] with Λ hp hn hx hy
  have hs := Odd.Free.Schedule.restrict h hν (abs_nonneg _) le_rfl Λ
  rw [Replica.Free.field_abs,Replica.Free.field_zero] at hs
  have hh := finite_excess hs (restrict ha hν Λ) (by rwa [hx,hy])
  rw [hx,hy,Replica.Free.load_trim a b hp hn] at hh
  simpa only [trim_join,Replica.Free.field_abs] using hh

end Through

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd
