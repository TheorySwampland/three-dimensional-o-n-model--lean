module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Charge.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Word.Site
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Word.Positive.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Surface.Parallel.Word

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Active

open Filter NonGaussian StatisticalMechanics
open NonGaussian.Bridge NonGaussian.Bridge.Arm
open Collision (State siteMoment siteMoment_re)
open Collision.Group.Word

theorem site_group {ν : State} (hν : Active ν)
    (p n a b : List Site) (he : a.length = b.length) :
    Bound (siteMoment ν) p n a b := by
  obtain ⟨β,hβ,rfl⟩ := hν
  let A (Λ : Finset Site) : Collision.Stable.Data Site := if h0 : (0 : Site) ∈ Λ then
    fun l m => onGraph (freeGraph hβ.1.le Λ) (l.map (retract h0)) (m.map (retract h0))
    else 0
  have h0 : ∀ᶠ Λ : Finset Site in atTop, (0 : Site) ∈ Λ :=
    (eventually_ge_atTop ({0} : Finset Site)).mono fun _ hl => hl (Finset.mem_singleton_self _)
  refine Bound.of_tendsto (A := A) (L := atTop) ?_ ?_
  · filter_upwards [h0] with Λ hΛ
    rw [show A Λ = _ from dite_eq_left hΛ]
    exact Bound.pull (retract hΛ) (finite (freeGraph hβ.1.le Λ) _ _ _ _ (by
      simpa only [List.length_map] using he))
  · intro l m
    rw [(Active.of_mem hβ).siteMoment_real, siteMoment_re]
    refine (tendsto_readCharge hβ.1.le (labels l / labels m)).ofReal.congr' ?_
    filter_upwards [h0, ((local_labels l).div (local_labels m)).finite hβ.1.le]
      with Λ hΛ hf
    rw [show A Λ = _ from dite_eq_left hΛ, ← hf hΛ, map_div, relabel_labels, relabel_labels]
    rfl


section
open Collision.Removal (All Test spin extend value value_spin mark_map)

variable {ν : State}

private theorem spin_bound (hν : Active ν) (p n a b : List Site)
    (he : a.length = b.length) :
    Bound (value ν) (p.map spin) (n.map spin) (a.map spin) (b.map spin) := by
  have hpair (i j : Site) : value ν [spin i] [spin j] = siteMoment ν [i] [j] :=
    value_spin ν [i] [j]
  have h := site_group hν p n a b he
  constructor
  · simpa only [loss, mark_map, ← List.map_append, value_spin, hpair] using h.upper
  · simpa only [loss, mark_map, ← List.map_append, value_spin, hpair] using h.lower

theorem positive_group (hν : Active ν) {p n a b : List Test}
    (hp : All p) (hn : All n) (ha : All a) (hb : All b) (he : a.length = b.length) :
    Bound (value ν) p n a b := by
  refine extend (fun l => Bound (value ν) l n a b) (fun P => ?_)
    (fun _ _ _ _ _ _ => Bound.mix_first_pos) hp
  refine extend (fun l => Bound (value ν) (P.map spin) l a b) (fun N => ?_)
    (fun _ _ _ _ _ _ => Bound.mix_first_neg) hn
  refine extend (fun l => l.length = b.length → Bound (value ν) (P.map spin) (N.map spin) l b)
    (fun A => ?_) ?_ ha he
  · refine extend (fun l => (A.map spin).length = l.length →
      Bound (value ν) (P.map spin) (N.map spin) (A.map spin) l) (fun B h => ?_) ?_ hb
    · exact spin_bound hν P N A B (by simpa only [List.length_map] using h)
    · intro s t u v r q hr hq hu hv h
      apply Bound.mix_second_neg hr hq
      · exact hu (by simpa only [List.length_append, List.length_cons] using h)
      · exact hv (by simpa only [List.length_append, List.length_cons] using h)
  · intro s t u v r q hr hq hu hv h
    apply Bound.mix_second_pos hr hq
    · exact hu (by simpa only [List.length_append, List.length_cons] using h)
    · exact hv (by simpa only [List.length_append, List.length_cons] using h)

end

open Collision Collision.Cloud
open Replica.Free (Dose)
open Collision.Ring (spinUnit spinUnit_pos)

theorem table_group {ν : State} (hν : Active ν) (z : UnitFn) (v : ℕ)
    {P N A B : List Dose} (hp : Pos P) (hn : Pos N) (ha : Pos A) (hb : Pos B)
    (he : A.length = B.length) : Collision.Group.Word.Bound (table ν z v) P N A B := by
  have hg := positive_group hν (smear_all hp) (smear_all hn) (smear_all ha)
    (smear_all hb) (by simpa only [List.length_map] using he)
  have hl : Collision.Group.Word.Bound (lattice ν) P N A B := Collision.Group.Word.Bound.pull smear hg
  exact hl.scale _ (fun _ => (spinUnit_pos z v).le)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Active
