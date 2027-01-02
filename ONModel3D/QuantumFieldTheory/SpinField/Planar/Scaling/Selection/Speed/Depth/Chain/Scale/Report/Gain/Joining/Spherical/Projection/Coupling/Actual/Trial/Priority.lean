module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Trial.Division

/-! Select a hit of minimum priority. Equal priorities use the smallest
receiving cell number and never the position in a word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture

open Spherical
open Spherical.Atlas (chart_continuous chart_norm)
open UniqueCFT.Rigidity.Profile (Vector)
open MeasureTheory Filter
open scoped Topology Classical

open Finset

variable {I A : Type} [LinearOrder I] {s : I → Set Atlas.Space}
    {d : A → Set Atlas.Space} {r : A → ℝ} {c : A → I}
    {x : Atlas.Space} {i j : I} {a b : A}

def Winner (d : A → Set Atlas.Space) (r : A → ℝ) (c : A → I) (a : A)
    (x : Atlas.Space) : Prop :=
  x ∈ d a ∧ ∀ b, x ∈ d b → r a ≤ r b ∧ (r a = r b → c a ≤ c b)

theorem Winner.agree (ha : Winner d r c a x) (hb : Winner d r c b x) : c a = c b := by
  have h := ha.2 b hb.1
  have k := hb.2 a ha.1
  have he := le_antisymm h.1 k.1
  exact le_antisymm (h.2 he) (k.2 he.symm)

theorem winner [Fintype A] (r : A → ℝ) (c : A → I) (hx : ∃ a, x ∈ d a) :
    ∃ a, Winner d r c a x := by
  let t := univ.filter fun a => x ∈ d a
  have ht : t.Nonempty := by
    obtain ⟨a,ha⟩ := hx
    exact ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  obtain ⟨a,ha,hr⟩ := t.exists_min_image r ht
  let v := t.filter fun b => r b = r a
  have hv : v.Nonempty := ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩
  obtain ⟨b,hb,hc⟩ := v.exists_min_image c hv
  obtain ⟨hb,he⟩ := mem_filter.mp hb
  refine ⟨b,(mem_filter.mp hb).2,?_⟩
  intro b' hb'
  have ht' : b' ∈ t := mem_filter.mpr ⟨mem_univ _,hb'⟩
  exact ⟨he.trans_le (hr b' ht'),fun h => hc _ (mem_filter.mpr ⟨ht',h.symm.trans he⟩)⟩

theorem winner_measurable [Fintype A] (hd : ∀ a, MeasurableSet (d a)) (r : A → ℝ)
    (c : A → I) (a : A) : MeasurableSet {x | Winner d r c a x} := by
  let v (b : A) : Set Atlas.Space :=
    if r a ≤ r b ∧ (r a = r b → c a ≤ c b) then Set.univ else (d b)ᶜ
  have he : {x | Winner d r c a x} = d a ∩ ⋂ b, v b := by
    ext x
    rw [Set.mem_inter_iff,Set.mem_iInter]
    change (_ ∧ ∀ b, x ∈ d b → _) ↔ _
    refine and_congr Iff.rfl (forall_congr' fun b => ?_)
    unfold v
    by_cases h : r a ≤ r b ∧ (r a = r b → c a ≤ c b)
    · rw [ite_eq_left h]
      exact ⟨fun _ => Set.mem_univ _,fun _ _ => h⟩
    rw [ite_eq_right h]
    exact ⟨fun h' hx => h (h' hx),fun h' hx => (h' hx).elim⟩
  rw [he]
  refine (hd a).inter (.iInter fun b => ?_)
  unfold v
  split
  · exact MeasurableSet.univ
  exact (hd b).compl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture
end
