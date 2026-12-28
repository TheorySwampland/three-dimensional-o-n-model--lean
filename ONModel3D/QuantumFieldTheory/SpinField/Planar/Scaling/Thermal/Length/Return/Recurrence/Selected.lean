module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Recurrence.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Prepare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Lattice

/-! A positive family produces one realized normalized law whose second
collision reading is strictly positive. The choice retains arbitrary
additional countably many readings on the original schedule. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

open Critical Collision Filter
open FirstZero.Return (Tail)
open FirstZero.Orbit (Cycle unitReading)
open IntegerCharge.Growth.Return (Visits Carries Reads)
open Reheat (profile)
open Collision.Ring (Gauge)

variable {D c ε : ℝ}

namespace Return

variable {s : Schedule D} {F : Tail → FieldLaw 2} {S : LatticeFamily}

theorem Positive.selected_with (h : Positive F ε) (hF : Family s F) (hD : 0 < D)
    (hc : 0 < c) (hd : Density D c) (hm : Meeting D) (hg : WindowGap D)
    (hS : IsRawField S) {ι : Type} [Countable ι] (f : ι → Tail → ℝ)
    (hf : ∀ i, @Measurable Tail ℝ (borel Tail) _ (f i)) :
    ∃ (q : Cycle) (ν : Path) (z : UnitFn) (U : Tail) (Γ : Gauge),
      Visits middle q ∧ Carries F q ∧ Returns (F q.main) q ∧ (∀ i, Reads q (f i)) ∧
      SelectedAt ν S z (normalized (F q.main)) Γ {q with main := U} ∧ BoxBound ν z Γ ∧
      Γ.radial = (fun r => (profile (F q.main) 1)⁻¹ * profile (F q.main) r) ∧
      0 < unitReading (normalized (F q.main)) 2 := by
  obtain ⟨q,hv,hcarr,hret,ht,hw⟩ := hF.choose_with hc hd f hf
  have ho := hF.origin q.main
  obtain ⟨ν,z,U,Γ,hs,hb,hr,hp,hl⟩ := ho.prepare hD hc hd hm hg hS
  have hi := hc.trans_le (hF.profile_one hd q.main)
  exact ⟨q,ν,z,U,Γ,hv,hcarr,hret,ht,
    ho.selected_at (q := q) hg hi hs hr hp hl (hw hs.toSnapshot),hb,hr,
    h.second hF hc hd q.main hs.toSnapshot⟩

theorem Positive.selected (h : Positive F ε) (hF : Family s F) (hD : 0 < D)
    (hc : 0 < c) (hd : Density D c) (hm : Meeting D) (hg : WindowGap D)
    (hS : IsRawField S) :
    ∃ (ν : Path) (z : UnitFn) (μ : FieldLaw 2) (Γ : Gauge) (q : Cycle),
      SelectedAt ν S z μ Γ q ∧ BoxBound ν z Γ ∧ 0 < unitReading μ 2 := by
  obtain ⟨q,ν,z,U,Γ,_,_,_,_,hs,hb,_,hp⟩ :=
    h.selected_with hF hD hc hd hm hg hS (fun i : Empty => i.elim) (fun i => i.elim)
  exact ⟨ν,z,_,Γ,{q with main := U},hs,hb,hp⟩

end Return

theorem selected_of_not_noPlateau (hD : 0 < D) (hc : 0 < c) (hd : Density D c)
    (hm : Meeting D) (hg : WindowGap D) (hbad : ¬ NoPlateau) :
    ∃ (ν : Return.Path) (S : LatticeFamily) (z : UnitFn) (μ : FieldLaw 2)
      (Γ : Gauge) (q : Cycle),
      Return.SelectedAt ν S z μ Γ q ∧ Return.BoxBound ν z Γ ∧ 0 < unitReading μ 2 := by
  obtain ⟨_,_,hcomp⟩ := hm.comparison hc hd
  obtain ⟨s,F,ε,hF,h⟩ := Return.positive_family hD hc hd hm hcomp hg hbad
  obtain ⟨ν,z,μ,Γ,q,hs,hb,hp⟩ :=
    h.selected hF hD hc hd hm hg (isLatticeField (fun _ => ⟨1,zero_lt_one⟩))
  exact ⟨ν,_,z,μ,Γ,q,hs,hb,hp⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length
