module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Gate.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Gate.Restrict
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Zero
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Schedule

/-! Take the free limit with a fixed signed vertical field. The
readout of the neutral group at zero field keeps its original charge
labels, including all multiplicities. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Gate

open Filter NonGaussian
open Free (Dose Legs)

variable {ν : State} {v : Dose} {a b : Site → ℝ} {S : Site → Site → Prop}
    {d : ℕ} {r A B L : ℝ} {P N : Legs} {X Y : List Site}

theorem unit_eq (hν : IsFreeBoundaryState betaChi ν) (X Y : List Site) :
    Free.physical ν 0 (pack X) (pack Y) = (siteMoment ν X Y).re := by
  rw [Free.physical_zero hν]
  have ht (l : List Site) : tags true (pack l) = l ∧ tags false (pack l) = [] := by
    induction l with
    | nil => exact ⟨rfl,rfl⟩
    | cons x l ih =>
      simp_all [tags,pack]
  rw [(ht X).1,(ht Y).1,(ht X).2,(ht Y).2]
  simp [siteMoment]

theorem free_neutral (hν : IsFreeBoundaryState betaChi ν)
    (h : Free.Schedule ν |v| 0 a b L 0 S)
    (ha : Access (Free.edge ν) ⇑|v| a b S d r A B P N X Y)
    (hb : Access (Free.edge ν) ⇑|v| a b S d r A B P N Y X)
    (he : X.length = Y.length) :
    |Free.physical ν v (P ++ pack X) (N ++ pack Y) -
      Free.physical ν v P N * (siteMoment ν X Y).re| ≤
      Free.mass ν |v| * (2 * cost d (3*L) r A B X.length Y.length) * Probe.load a b P N := by
  rw [← unit_eq hν X Y]
  refine le_of_tendsto_of_tendsto
    ((Free.tendsto_physical hν v _ _).sub ((Free.tendsto_physical hν v P N).mul
      (Free.tendsto_physical hν 0 (pack X) (pack Y)))).abs
    (((Free.tendsto_mass hν |v|).mul_const (2 * cost d (3*L) r A B X.length Y.length)).mul_const
      (Probe.load a b P N)) ?_
  filter_upwards [Free.inside_eventually P, Free.inside_eventually N,
    trim_length_eventually X, trim_length_eventually Y] with Λ hp hn hx hy
  have hs := h.restrict hν (abs_nonneg _) le_rfl Λ
  rw [Free.field_abs,Free.field_zero] at hs
  have hh := finite_neutral hs (ha.restrict hν Λ) (hb.restrict hν Λ) (by rw [hx,hy,he])
  rw [hx,hy,Free.load_trim a b hp hn] at hh
  simpa only [trim_join,trim_pack,Free.field_zero,Free.field_abs] using hh

theorem free_excess (hν : IsFreeBoundaryState betaChi ν)
    (h : Free.Schedule ν |v| 0 a b L 0 S)
    (ha : Access (Free.edge ν) ⇑|v| a b S d r A B P N X Y)
    (he : X.length < Y.length) :
    |Free.physical ν v (P ++ pack X) (N ++ pack Y)| ≤
      Free.mass ν |v| * cost d (3*L) r A B X.length Y.length * Probe.load a b P N := by
  refine le_of_tendsto_of_tendsto (Free.tendsto_physical hν v _ _).abs
    (((Free.tendsto_mass hν |v|).mul_const (cost d (3*L) r A B X.length Y.length)).mul_const
      (Probe.load a b P N)) ?_
  filter_upwards [Free.inside_eventually P, Free.inside_eventually N,
    trim_length_eventually X, trim_length_eventually Y] with Λ hp hn hx hy
  have hs := h.restrict hν (abs_nonneg _) le_rfl Λ
  rw [Free.field_abs,Free.field_zero] at hs
  have hh := finite_excess hs (ha.restrict hν Λ) (by rwa [hx,hy])
  rw [hx,hy,Free.load_trim a b hp hn] at hh
  simpa only [trim_join,Free.field_abs] using hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Gate
