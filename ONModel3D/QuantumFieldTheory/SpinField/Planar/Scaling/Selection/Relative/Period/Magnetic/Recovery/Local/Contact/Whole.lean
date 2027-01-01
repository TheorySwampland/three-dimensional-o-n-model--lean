module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Contact.Inside
import Mathlib.Tactic.Linarith

/-! Decompose the full physical cutoff in the letter cube into the bounded remainder and the inner annulus. Other legs impose no further hole once the cutoff is sufficiently small. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Contact

open Network Network.Flow MeasureTheory Set Filter
open Flow.Slot (Mass point scale Room)
open Placement (Layout)
open Critical (Spacing)
open UniqueCFT.Rigidity.Arc (Jet)
open QFTInfra.Foundation (Point radius)
open Current.Multiple (norm_le_radius radius_le_norm)
open scoped Topology Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {q u v γ : ℝ} {η : Wide} {k : ℕ}
    {S : Set (Point 2)}


open Module
open Selection.Return.Local.Response
open Power (shift)
open Word (Rule Data Charged Recognizes attach leg)
open Mark.Book (Remote)
attribute [local instance] jetGroup jetSpace jetComplete

variable {n : ℕ} {P : Family → Jet ℂ n} {H : Family → Jet ℂ (n+1)} {D : Data n}
    {P₀ : Probes n F q} {P₁ : Probes n F u} {d : Jet ℂ n}
    {X : Values n (Mass F q)}
    (a : Aperture F q v u k)
    (h₀ : Room F q η γ) (b₀ : Flow.Slot.Placement F q)
    (h : Room F u η γ) (b : Flow.Slot.Placement F u)
    (p : Full.Chart η P₀ P) (p' : Full.Chart η P₁ P)
    (r : Rule F P H D) (hd : Charged F P D d) (hv : Recognizes P₀ D X)
    {O : Family} (ho : Exterior F u O) (hp : Plain O)


variable (i : Fin 2)
local notation "W" => attach O i F.ends.unit

def block (F : Network.Flow.Frame κ) (v t : ℝ) :=
  annulus (tip F v) (t*F.ends.unit.val)

theorem union (F : Network.Flow.Frame κ) (hv : 0 < v) {t : ℝ} (ht : t * F.ends.unit.val < tip F v) :
    cube v ∩ {y | t * F.ends.unit.val < radius y} = rest F v ∪ block F v t := by
  ext y
  constructor
  · rintro ⟨hy,he⟩
    rcases lt_or_ge (tip F v) (radius y) with h|h
    · exact Or.inl ⟨hy,h⟩
    exact Or.inr ⟨he,h⟩
  rintro (⟨hy,he⟩|⟨hy,he⟩)
  · exact ⟨hy,ht.trans he⟩
  exact ⟨mem_cube.mpr ((norm_le_radius y).trans_lt (he.trans_lt (tip_lt F hv))),hy⟩

include ho hp h

theorem clip (hu : v < u) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Set.EqOn (D.clipped W t)
      ({y | t*F.ends.unit.val < radius y}.indicator (D.density W)) (cube v) := by
  have hh (j : Fin O.1) :
      ∀ᶠ t in 𝓝[>] (0:ℝ), t*(O.2 j).first < u-v :=
    (Insertion.Shrinks.radius (O.2 j).first_pos).tendsto.eventually (gt_mem_nhds (sub_pos.mpr hu))
  have hu' : 0 < u := lt_of_lt_of_le (by norm_num) h.lower
  filter_upwards [eventually_all.mpr hh] with t ht y hy
  have he : (∀ j, t*(W.2 j).first < radius (y-(W.2 j).center)) ↔ t * F.ends.unit.val < radius y := by
    constructor
    · intro ha
      have hz := ha (Fin.natAdd O.1 (0 : Fin 1))
      change t * (Fin.append O.2 (leaf ((0,F.ends.unit),i)).2 _).first <
        radius (y-(Fin.append O.2 (leaf ((0,F.ends.unit),i)).2 _).center) at hz
      simp only [leaf,Fin.append_right] at hz
      change t * F.ends.unit.val < radius (y-0) at hz
      rwa [sub_zero] at hz
    intro hz j
    change t * (Fin.append O.2 (leaf ((0,F.ends.unit),i)).2 j).first <
      radius (y-(Fin.append O.2 (leaf ((0,F.ends.unit),i)).2 j).center)
    cases j using Fin.addCases with
    | left j =>
      rw [Fin.append_left]
      refine lt_of_lt_of_le ?_ (norm_le_radius _)
      rw [norm_sub_rev]
      linarith only [ht j,Word.outside_norm ho hu' hp h.fit.one j,
        mem_cube.mp hy,norm_sub_norm_le (O.2 j).center y]
    | right j =>
      rw [Fin.append_right]
      change t * F.ends.unit.val < radius (y-0)
      rwa [sub_zero]
  unfold Data.clipped Insertion.hard
  by_cases hz : t * F.ends.unit.val < radius y
  · rw [ite_eq_left (he.mpr hz),indicator_of_mem hz]
  rw [ite_eq_right (he.not.mpr hz),indicator_of_notMem hz]

include r b

theorem decomposed (hv : 0 < v) (hu : v < u) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), (∫ z in cube v, D.clipped W t z) =
      (∫ z in rest F v, D.density W z) + ∫ z in block F v t, D.density W z := by
  have ha := Insertion.Shrinks.radius F.ends.unit.property
  filter_upwards [clip (D := D) h ho hp i hu,ha.pos,
    ha.tendsto.eventually (gt_mem_nhds (tip_pos F hv))] with t hc ht ht'
  have hm : MeasurableSet {y : Point 2 | t * F.ends.unit.val < radius y} :=
    measurableSet_lt measurable_const
      (show Continuous (fun y : Point 2 => radius y) by unfold radius; fun_prop).measurable
  have hi := density_integrable h b r ho hp hv hu i (rest_ring F v).measurable
    (rest_ring F v).inside (tip_pos F hv) (rest_ring F v).lower
  have hh : IntegrableOn (D.density W) (block F v t) := by
    refine density_integrable h b r ho hp hv hu i (measurable_annulus _ _) ?_ ht (fun _ hy => hy.1)
    exact fun _ hy => mem_cube.mpr ((norm_le_radius _).trans_lt (hy.2.trans_lt (tip_lt F hv)))
  rw [setIntegral_congr_fun (show MeasurableSet (cube v) from measurableSet_ball) hc,setIntegral_indicator hm,union F hv ht']
  exact setIntegral_union (disjoint_left.mpr fun _ hy hz => hy.2.not_ge hz.2)
    (measurable_annulus _ _) hi hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Contact
end
