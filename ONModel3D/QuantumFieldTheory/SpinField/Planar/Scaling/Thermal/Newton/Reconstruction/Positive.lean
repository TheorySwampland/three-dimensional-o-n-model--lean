module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Reconstruction.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Removal.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Top.Edge.Definition
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Removal.Estimate
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Top.Edge.Positive
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Word.Linear

/-! Free-state sign and marked-leg inequalities for arbitrary nonnegative
samples. The positive span may vary with both temperature and spacing. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Reconstruction

open Critical NonGaussian
open Collision (State UnitFn siteMoment Window Windows moment moment_re_comm)
open Collision.Removal (Test Positive All Sign Bound Reverse spin extend value mark
  value_spin value_left value_right mark_cons mark_map mark_erase sample sample_value
  sample_positive sample_all sign_mix bound_head bound_left bound_right
  mix_source mix_sink mix_positive mix_negative)

variable {ν : State} {S : LatticeFamily}

section
variable {p n : List Test} {x y : Test}

theorem sign (hν : Return.Active ν) (hp : All p) (hn : All n) :
    Sign (value ν p n) (p.length ≠ n.length) := by
  refine extend (fun l => Sign (value ν l n) (l.length ≠ n.length)) (fun P => ?_) ?_ hp
  · refine extend (fun l => Sign (value ν (P.map spin) l) ((P.map spin).length ≠ l.length))
      (fun N => ?_) ?_ hn
    · simp only [value_spin, List.length_map]
      exact ⟨siteMoment_real hν P N, siteMoment_nonneg hν P N, siteMoment_unbalanced hν⟩
    · intro s t u v a b ha hb hu hv
      simp only [List.length_append, List.length_cons, value_right] at *
      exact sign_mix ha hb hu hv
  · intro s t u v a b ha hb hu hv
    simp only [List.length_append, List.length_cons, value_left] at *
    exact sign_mix ha hb hu hv

private theorem bound_sites (hν : Return.Active ν) (x : Site)
    (p n : List Site) : Bound ν (spin x) (p.map spin) (n.map spin) := by
  unfold Bound
  rw [← List.map_cons, value_spin, mark_map, mark_erase]
  · refine (siteMoment_remove hν x p n).trans_eq ?_
    refine congrArg List.sum (List.map_congr_left fun y _ => ?_)
    rw [value_spin]
    change _ = (value ν ([x].map spin) ([y].map spin)).re * _
    rw [value_spin, siteMoment_singleton hν, Complex.ofReal_re]
  · intro y l m h
    rw [value_spin, value_spin]
    have he : siteMoment ν p l = siteMoment ν p m := by
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun σ => ?_)
      dsimp only
      rw [(h.map (fun i => (StatisticalMechanics.PhaseDiagram.XY.point (σ i) : ℂ))).prod_eq]
    rw [he]

theorem bound (hν : Return.Active ν) {x : Test}
    (hx : Positive x) (hp : All p) (hn : All n) : Bound ν x p n := by
  induction hx with
  | mix _ _ ha hb hu hv => exact bound_head ha hb hu hv
  | atom a =>
    refine extend (fun l => Bound ν (spin a) l n) (fun P => ?_)
      (fun _ _ _ _ _ _ => bound_left) hp
    exact extend (fun l => Bound ν (spin a) (P.map spin) l) (bound_sites hν a P)
      (fun _ _ _ _ _ _ => bound_right) hn

private theorem reverse_sites (hν : Return.Active ν) (a b : Site) (p n : List Site) :
    Reverse ν (spin a) (spin b) (p.map spin) (n.map spin) := by
  rw [Reverse,← List.map_cons,← List.map_cons,mark_map,value_spin,value_spin]
  have hpair (u v : Site) : value ν [spin u] [spin v] = siteMoment ν [u] [v] :=
    value_spin ν [u] [v]
  simp only [hpair,← List.map_cons,value_spin]
  exact site_reverse hν a b p n

private theorem reverse_bound (hν : Return.Active ν) (hx : Positive x)
    (hy : Positive y) (hp : All p) (hn : All n) : Reverse ν x y p n := by
  induction hx with
  | mix _ _ ha hb hu hv => exact mix_source ha hb hu hv
  | atom a =>
    induction hy with
    | mix _ _ ha hb hu hv => exact mix_sink ha hb hu hv
    | atom b =>
      refine extend (fun l => Reverse ν (spin a) (spin b) l n) (fun P => ?_)
        (fun _ _ _ _ _ _ => mix_positive) hp
      exact extend (fun l => Reverse ν (spin a) (spin b) (P.map spin) l)
        (reverse_sites hν a b P) (fun _ _ _ _ _ _ => mix_negative) hn

end

variable {a b : RealTest} {p n : List RealTest}

theorem law_moment_sign (hν : Return.Active ν) (hS : IsRawField S)
    (z : UnitFn) (d : Spacing) (hp : Windows p) (hn : Windows n) :
    Sign (moment (law ν S z d) p n) (p.length ≠ n.length) := by
  simpa only [sample_value, List.length_map] using
    sign hν (sample_all hS z d hp) (sample_all hS z d hn)

theorem law_moment_remove (hν : Return.Active ν) (hS : IsRawField S)
    (z : UnitFn) (d : Spacing) (ha : Window a) (hp : Windows p) (hn : Windows n) :
    (moment (law ν S z d) (a :: p) n).re ≤
      ∑ j : Fin n.length, (moment (law ν S z d) [a] [n.get j]).re *
        (moment (law ν S z d) p (n.eraseIdx j.val)).re := by
  have h := bound hν (sample_positive hS z d ha) (sample_all hS z d hp) (sample_all hS z d hn)
  rw [Bound, ← List.map_cons, sample_value, mark_map] at h
  exact h.trans_eq (Finset.sum_congr rfl fun i _ => by
    dsimp only
    rw [sample_value, ← sample_value ν hS z d [a] [n.get i]]
    rfl)

private theorem law_reverse (hν : Return.Active ν) (hS : IsRawField S)
    (z : UnitFn) (d : Spacing) (ha : Window a) (hb : Window b) (hp : Windows p) (hn : Windows n) :
    let M := moment (law ν S z d)
    (M [a] [b]).re * (M p n).re ≤ (M (a::p) (b::n)).re +
      mark (fun t m => (M [t] [b]).re * (M (a::m) n).re) p := by
  have h := reverse_bound hν (sample_positive hS z d ha) (sample_positive hS z d hb)
    (sample_all hS z d hp) (sample_all hS z d hn)
  rw [Collision.Removal.Reverse,← List.map_cons,← List.map_cons,mark_map,sample_value,sample_value] at h
  have hpair (u v : RealTest) :
      Collision.Removal.value ν [sample hS z d u] [sample hS z d v] = moment (law ν S z d) [u] [v] :=
    sample_value ν hS z d [u] [v]
  simp only [hpair,← List.map_cons,sample_value] at h
  exact h

theorem law_edge (hν : Return.Active ν) (hS : IsRawField S)
    (z : UnitFn) (d : Spacing) (ha : Window a) (hb : Window b) (hp : Windows p) (hn : Windows n) :
    Collision.Top.Edge (moment (law ν S z d)) a b p n := by
  let μ := law ν S z d
  have hap : Windows (a::p) := List.forall_mem_cons.mpr ⟨ha,hp⟩
  have h : (moment μ (b::n) (a::p)).re ≤
      mark (fun t m => (moment μ [b] [t]).re * (moment μ n m).re) (a::p) :=
    law_moment_remove hν hS z d hb hn hap
  rw [mark_cons,moment_re_comm μ (b::n),moment_re_comm μ [b] [a],moment_re_comm μ n p] at h
  refine abs_le.mpr ⟨?_,?_⟩
  · have hr := law_reverse hν hS z d ha hb hp hn
    dsimp only at hr
    linarith only [hr]
  · refine sub_le_iff_le_add'.mpr (h.trans_eq ?_)
    apply congrArg ((moment μ [a] [b]).re * (moment μ p n).re + ·)
    exact Finset.sum_congr rfl fun i _ => by
      dsimp only
      rw [moment_re_comm μ [b],moment_re_comm μ n]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Reconstruction
