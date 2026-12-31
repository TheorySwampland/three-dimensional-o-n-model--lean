module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Path.Basic

/-! Stopping a connection at a cut. The part before the first crossing
uses only retained edges with both endpoints on the starting side.
The same argument on its complement gives the exterior suffix. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Flag

open ExternalField.Decay (target)
open Finset

variable {A B : Finset Bond} {U S : Finset Site} {x y : Site}

theorem conn_until {P : Site → Prop} (hx : P x) (h : conn A x y)
    (keep : ∀ e ∈ A, P e.1 → P (target e) → e ∈ B) :
    (P y ∧ conn B x y) ∨ ∃ e ∈ A,
      (P e.1 ∧ ¬ P (target e) ∧ conn B x e.1) ∨
      (P (target e) ∧ ¬ P e.1 ∧ conn B x (target e)) := by
  refine or_iff_not_imp_left.mpr fun hn => ?_
  by_contra hc
  apply hn
  refine (conn_iff h (P := fun v => P v ∧ conn B x v) ?_).mp ⟨hx,conn_refl ..⟩
  intro e he
  constructor
  · rintro ⟨hp,hp'⟩
    have ht : P (target e) := by
      by_contra ht
      exact hc ⟨e,he,.inl ⟨hp,ht,hp'⟩⟩
    exact ⟨ht,conn_trans hp' (conn_edge (keep e he hp ht))⟩
  rintro ⟨ht,ht'⟩
  have hp : P e.1 := by
    by_contra hp
    exact hc ⟨e,he,.inr ⟨ht,hp,ht'⟩⟩
  exact ⟨hp,conn_trans ht' (conn_symm (conn_edge (keep e he hp ht)))⟩

theorem hit_cut {P : Site → Prop} (hx : P x) (hy : P y → y ∈ S) (h : conn A x y)
    (keep : ∀ e ∈ A, P e.1 → P (target e) → e ∈ B)
    (left : ∀ e ∈ A, P e.1 → ¬ P (target e) → e.1 ∈ S)
    (right : ∀ e ∈ A, P (target e) → ¬ P e.1 → target e ∈ S) :
    hit B x S := by
  rcases conn_until hx h keep with ⟨hp,hp'⟩|⟨e,he,hc|hc⟩
  · exact ⟨y,hy hp,hp'⟩
  · exact ⟨_,left e he hc.1 hc.2.1,hc.2.2⟩
  exact ⟨_,right e he hc.1 hc.2.1,hc.2.2⟩

theorem hit_region (hx : x ∈ U) (hy : y ∈ U → y ∈ S) (h : conn A x y)
    (left : ∀ e : Bond, e.1 ∈ U → target e ∉ U → e.1 ∈ S)
    (right : ∀ e : Bond, target e ∈ U → e.1 ∉ U → target e ∈ S) :
    hit (A ∩ bonds U) x S :=
  hit_cut (P := fun v => v ∈ U) hx hy h
    (fun _ he hu hv => mem_inter.mpr ⟨he,mem_bonds.mpr ⟨hu,hv⟩⟩)
    (fun e _ => left e) (fun e _ => right e)

/-- Travel through the interior and one crossing edge. -/
theorem hit_crossing (hx : x ∈ U) (hy : y ∉ U) (h : conn A x y) :
    hit (A ∩ incidentBonds U) x (neighborhood U \ U) := by
  have keep : ∀ e ∈ A, e.1 ∈ U → target e ∈ U → e ∈ A ∩ incidentBonds U :=
    fun _ he hu _ => mem_inter.mpr ⟨he,mem_incident.mpr (.inl hu)⟩
  rcases conn_until (P := fun v => v ∈ U) hx h keep with ⟨hp,_⟩|⟨e,he,hc|hc⟩
  · exact (hy hp).elim
  · have hi : e ∈ incidentBonds U := mem_incident.mpr (.inl hc.1)
    exact ⟨target e,mem_sdiff.mpr ⟨(endpoints_mem hi).2,hc.2.1⟩,
      conn_trans hc.2.2 (conn_edge (mem_inter.mpr ⟨he,hi⟩))⟩
  have hi : e ∈ incidentBonds U := mem_incident.mpr (.inr hc.1)
  exact ⟨e.1,mem_sdiff.mpr ⟨(endpoints_mem hi).1,hc.2.1⟩,
    conn_trans hc.2.2 (conn_symm (conn_edge (mem_inter.mpr ⟨he,hi⟩)))⟩

/-- From the outside, stop at the last exterior neighbor of the region.
In particular, the crossing edge is not needed in the exterior graph. -/
theorem hit_exterior (hx : x ∉ U) (hy : y ∈ U) (h : conn A x y) :
    hit (A \ incidentBonds U) x (neighborhood U \ U) := by
  refine hit_cut (P := fun v => v ∉ U) hx (fun hn => (hn hy).elim) h ?_ ?_ ?_
  · exact fun _ he hu hv => mem_sdiff.mpr ⟨he,fun hi => (mem_incident.mp hi).elim hu hv⟩
  · exact fun e _ hu hv => mem_sdiff.mpr
      ⟨(endpoints_mem (e := e) (mem_incident.mpr (.inr (not_not.mp hv)))).1,hu⟩
  exact fun e _ hu hv => mem_sdiff.mpr
    ⟨(endpoints_mem (e := e) (mem_incident.mpr (.inl (not_not.mp hv)))).2,hu⟩

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Flag
