module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period.Grid.Location
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period.Local.Definition

/-! # An exact lattice chart up to a margin of two time slices -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period.Grid

open StatisticalMechanics PhaseDiagram PhaseDiagram.Pressure
open PhaseDiagram.XY.Current (internalBonds mem_internal)


variable {L : ℕ}

theorem edge_start_axis {e f : Edge L (B L) (H L)}
    (hs : start (u L) e = start (u L) f) (hd : axis e = axis f) : e = f := by
  have ht := congrArg Prod.fst hs
  have hz := congrArg (fun p : Vertex L (B L) => p.2.val) hs
  rcases e with ⟨t,z | e⟩ <;> rcases f with ⟨s,w | f⟩
  · exact Prod.ext ht (congrArg Sum.inl (Subtype.ext hz))
  · exact ((horizontal f) hd.symm).elim
  · exact ((horizontal e) hd).elim
  · exact Prod.ext ht (congrArg Sum.inr (Subtype.ext (Prod.ext hz hd)))

theorem one_step_range (hL : 2 ≤ L) (i : Fin 3) :
    -(L : ℤ) < (Pi.single i 1 : Site) 0 ∧ (Pi.single i 1 : Site) 0 < L := by
  by_cases h : (0 : Fin 3) = i
  · rw [← h, Pi.single_eq_same]
    omega
  · rw [Pi.single_eq_of_ne h]
    omega

theorem edge_ext (hL : 2 ≤ L) {e f : Edge L (B L) (H L)}
    (hs : start (u L) e = start (u L) f) (ht : stop (v L) e = stop (v L) f) : e = f := by
  obtain ⟨ha, hb⟩ := directed e
  rw [hs, ht, (directed f).1] at ha
  rw [hs, ht, (directed f).2] at hb
  have h := eq_of_dropTime
    (time_injective (one_step_range hL _) (one_step_range hL _) (add_left_cancel ha))
    (add_left_cancel hb)
  apply edge_start_axis hs
  by_contra he
  have h' := congrFun h (axis e)
  rw [Pi.single_eq_of_ne he, Pi.single_eq_same] at h'
  exact zero_ne_one h'

theorem transverse_recover {x : Site} (hx : dropTime x ∈ base L) :
    (site L x).2.val = dropTime x := transverse_val hx

theorem site_adjacent {x : Site} (i : Fin 3) (hx : dropTime x ∈ base L)
    (hy : dropTime (x + Pi.single i 1) ∈ base L) :
    Adjacent (site L x) (site L (x + Pi.single i 1)) i := by
  refine ⟨Int.cast_add _ _, ?_⟩
  rw [transverse_recover hx, transverse_recover hy, dropTime_add]

theorem right_unique {p q s : Vertex L (B L)} {i : Fin 3}
    (hp : Adjacent p q i) (hs : Adjacent p s i) : q = s :=
  Prod.ext (hp.1.trans hs.1.symm) (Subtype.ext (hp.2.trans hs.2.symm))

theorem left_unique {p q s : Vertex L (B L)} {i : Fin 3}
    (hp : Adjacent p q i) (hs : Adjacent s q i) : p = s :=
  Prod.ext (add_right_cancel (hp.1.symm.trans hs.1))
    (Subtype.ext (add_right_cancel (hp.2.symm.trans hs.2)))

theorem chart_inj (hL : 2 ≤ L) :
    Set.InjOn (site L) (↑(box (L - 2 + 1)) : Set Site) := by
  have hmem {x : Site} (hx : x ∈ box (L - 2 + 1)) :
      dropTime x ∈ base L ∧ -(L : ℤ) < x 0 ∧ x 0 < L := by
    rw [box_mem_iff] at hx
    refine ⟨dropTime_mem ((box_mem_iff _ _).mpr fun i => ?_), ?_⟩
    · have hi := hx i
      omega
    · have ht := hx 0
      omega
  intro x hx y hy he
  have h := congrArg (fun p : Vertex L (B L) => p.2.val) he
  rw [transverse_recover (hmem hx).1, transverse_recover (hmem hy).1] at h
  exact eq_of_dropTime (time_injective (hmem hx).2 (hmem hy).2 (congrArg Prod.fst he)) h

theorem chart_mem {x : Site} (hL : 2 ≤ L) (hx : x ∈ box (L - 2)) (i : Fin 3) :
    dropTime x ∈ base L ∧ dropTime (x + Pi.single i 1) ∈ base L ∧
    dropTime (x - Pi.single i 1) ∈ base L := by
  rw [box_mem_iff] at hx
  refine ⟨dropTime_mem ?_, dropTime_mem ?_, dropTime_mem ?_⟩
  all_goals
    rw [box_mem_iff]
    intro j
    have hj := hx j
    have hstep : (Pi.single i (1 : ℤ) : Site) j = 0 ∨ (Pi.single i (1 : ℤ) : Site) j = 1 :=
      by by_cases h : j = i <;> simp [h]
    first
    | omega
    | simp only [Pi.add_apply, Pi.sub_apply]; omega

theorem chart_of_two (hL : 2 ≤ L) :
    Local.Chart (start (u L)) (stop (v L)) (site L) (L - 2) := by
  refine ⟨chart_inj hL, ?_, ?_, ?_⟩
  · intro x hx i
    obtain ⟨hm, hn, _⟩ := chart_mem hL hx i
    obtain ⟨e, he, hf, _⟩ := connect (site_adjacent i hm hn)
    exact ⟨e, ⟨he, hf⟩, fun f h => edge_ext hL (h.1.trans he.symm) (h.2.trans hf.symm)⟩
  · intro x hx e hs
    obtain ⟨hm, hn, _⟩ := chart_mem hL hx (axis e)
    have he : Adjacent (start (u L) e) (stop (v L) e) (axis e) := directed e
    rw [hs] at he
    exact ⟨axis e, right_unique he (site_adjacent _ hm hn)⟩
  · intro x hx e hs
    obtain ⟨hm, _, hn⟩ := chart_mem hL hx (axis e)
    have he : Adjacent (start (u L) e) (stop (v L) e) (axis e) := directed e
    rw [hs] at he
    have hh := site_adjacent (axis e) hn (by rw [sub_add_cancel]; exact hm)
    rw [sub_add_cancel] at hh
    exact ⟨axis e, left_unique he hh⟩

theorem chart (hL : 8 ≤ L) :
    Local.Chart (start (u L)) (stop (v L)) (site L) (L - 2) :=
  chart_of_two (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period.Grid
end
