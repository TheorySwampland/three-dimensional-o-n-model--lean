module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Single
import Mathlib.Tactic.Linarith

/-! A compact family of limiting laws admits common constants. The
multiplier on each visit belongs to one bounded interval, independent
of the visiting width and of the lattice reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter

open Critical Critical.Interaction Filter NonGaussian Set
open Stress.Fixed.Construction.Mesh
open Selection.Speed (spacing)
open scoped Topology

variable {ν : Grid.Law} {S : LatticeFamily} {p : RealTest} {P : FieldLaw 2}
    {F : Set (FieldLaw 2)} {b : ℝ}

/-- Common parameters on a neighborhood of all the given laws. -/
def Available (ν : Grid.Law) (S : LatticeFamily) (p : RealTest) (F : Set (FieldLaw 2))
    (b : ℝ) : Prop :=
  ∃ δ > (0:ℝ), ∃ C > (0:ℝ), ∃ D ≥ b, ∃ O : Set (FieldLaw 2),
    (∀ P ∈ F, O ∈ 𝓝 P) ∧ ∀ᶠ s : ℝ in atTop,
      law ν S (probeUnit ν S p) (spacing (Real.log s)) ∈ O →
        ∃ B ∈ Icc b D, Scaled ν s B δ C

theorem cover (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hc : IsCompact F) (hb : 1 ≤ b) (h : ∀ P ∈ F, VisitLaw ν S p P b) :
    Available ν S p F b := by
  refine hc.induction_on (p := fun G => Available ν S p G b) ?_ ?_ ?_ ?_
  · exact ⟨1,one_pos,1,one_pos,b,le_rfl,∅,fun _ h => h.elim,
      Eventually.of_forall fun _ h => h.elim⟩
  · rintro X Y hXY ⟨δ,hδ,C,hC,D,hD,O,hO,he⟩
    exact ⟨δ,hδ,C,hC,D,hD,O,fun P hP => hO P (hXY hP),he⟩
  · rintro X Y ⟨δ,hδ,C,hC,D,hD,O,hO,he⟩ ⟨γ,hγ,R,_,T,_,U,hU,hf⟩
    refine ⟨min δ γ,lt_min hδ hγ,max C R,hC.trans_le (le_max_left ..),
      max D T,hD.trans (le_max_left ..),O ∪ U,?_,?_⟩
    · intro P hP
      exact hP.elim (fun hx => mem_of_superset (hO P hx) subset_union_left)
        (fun hy => mem_of_superset (hU P hy) subset_union_right)
    filter_upwards [he,hf] with s hs ht hm
    rcases hm with hm | hm
    · exact Allows.relax (hs hm) hb (le_max_left ..) (min_le_left ..) (le_max_left ..)
    exact Allows.relax (ht hm) hb (le_max_right ..) (min_le_right ..) (le_max_right ..)
  intro P hP
  obtain ⟨δ,hδ,C,hC,D,hD,O,ho,hPO,he⟩ := (h P hP).neighborhood hν hS hp hb
  exact ⟨O,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hPO),δ,hδ,C,hC,D,hD,O,
    fun _ hx => ho.mem_nhds hx,he⟩

/-- The mirror input is required only on one ultrafilter over each
realizing sequence. Its exponents and radius can depend on that choice. -/
def Realized (ν : Grid.Law) (S : LatticeFamily) (p : RealTest) (P : FieldLaw 2) : Prop :=
  ∀ s : ℕ → ℝ, Tendsto s atTop atTop →
    Tendsto (fun i => law ν S (probeUnit ν S p) (spacing (Real.log (s i)))) atTop (𝓝 P) →
    ∃ u : Ultrafilter ℕ, (u : Filter ℕ) ≤ atTop ∧
      ∃ L d q A, MirrorLaws ν u s L d q A

theorem Realized.visit (h : Realized ν S p P) (hν : IsFreeBoundaryState betaChi ν)
    (ht : Current.BoundedTwist) (b : ℝ) : VisitLaw ν S p P b := by
  intro s hs hl
  obtain ⟨u,hu,L,d,q,A,hm⟩ := h s hs hl
  obtain ⟨δ,hδ,he⟩ := hm.single hν ht hu (hs.mono_left hu)
  obtain ⟨B,⟨C,hC,h⟩,hB⟩ := (he.and (eventually_ge_atTop b)).exists
  exact ⟨u,hu,δ,hδ,C,hC,B,hB,h⟩

theorem filters_of_mirror (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (ht : Current.BoundedTwist) (hc : IsCompact F) (hb : 1 ≤ b)
    (h : ∀ P ∈ F, Realized ν S p P) : Available ν S p F b :=
  cover hν hS hp hc hb fun P hP => (h P hP).visit hν ht b

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter
end
