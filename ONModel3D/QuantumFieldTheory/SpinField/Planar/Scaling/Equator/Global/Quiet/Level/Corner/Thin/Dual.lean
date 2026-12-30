module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Thin.Power
public import UniqueCFT.Conformal.Pressure.ThinUnion
import UniqueCFT.Entropy.Pulse.NotchCompare

/-! Identifying the upper complement of a shallow notch, on the original
plane. For two disjoint roofs, adding back one opening leaves exactly the
upper complement of the other. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Thin

open Set
open Arm.Slot.Step.Jump
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Geometry.Pulse
open UniqueCFT.Entropy UniqueCFT.Entropy.Pulse
open PulseWord.Algebra
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open scoped ENNReal ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {a w W h r c : ℝ} {A B : Set ℂ}

open Loop.Time Filter
open UniqueCFT.Entropy.Notch (opening opening_open upper_open upper_half)
open scoped Topology

variable {t : ℕ → ℝ} {V : Filter Light.Index} {f g : Profile}

/-- The complementary algebra after a shallow planar opening. -/
def RoofDual (G : Ground H) : Prop :=
  ∀ {f : Profile}, Roof f → ∀ᶠ s in 𝓝[>] (0:ℝ),
    PulseWord.Algebra.cap (G.net.cut 0).commutant (planeNet G.net (opening (s • f))) =
      planeNet G.net (Notch.upper (s • f) 0)

theorem roof_dual [TopologicalSpace.SeparableSpace H] (q : Lower.Source G t V)
    (p : ThinRange G.vacuum (planeNet G.net)) : RoofDual G := by
  intro f hf
  obtain ⟨x,O,hc⟩ := p.choice q.planar.isotone hf
  let K := q.motion
  let u := K.system.weyl.op (-x) 0
  have hp : conjugate u (G.net.cut 0) = G.net.cut 0 := K.system.horizontal _
  have hm {A : Set ℂ} (ho : IsOpen A) :
      conjugate u (planeNet G.net A) = planeNet G.net ((fun z => z+(x:ℂ)) ⁻¹' A) :=
    Capped.plane_move K.system x ho
  filter_upwards [hc,self_mem_nhdsWithin] with s h hs
  have hr := roof_scale hf (show 0 < s from hs)
  have he := h.dual q.covariant q.unit q.planar
    (Lower.Scale.removable q.rigid q.horizontal) q.outer (roof_placed hf hs x)
  suffices heq : conjugate u (PulseWord.Algebra.cap (G.net.cut 0).commutant
      (planeNet G.net (opening (s • f)))) =
      conjugate u (planeNet G.net (Notch.upper (s • f) 0)) by
    simpa only [conjugate_inv] using congrArg (conjugate u⁻¹) heq
  rw [PulseWord.Algebra.cap,← conjugate_commutant,conjugate_join,← conjugate_commutant,
    hp,hm (opening_open hr),hm (upper_open hr 0),exposed_placed,upper_placed]
  exact he

variable (q : Lower.Source G t V)
include q

theorem opening_join (hf : Roof f) (hg : Roof g) :
    planeNet G.net (opening (fun x => max (f x) (g x))) =
      join (planeNet G.net (opening f)) (planeNet G.net (opening g)) := by
  have he : opening (fun x => max (f x) (g x)) = opening f ∪ opening g := by
    ext z
    simp [opening,Notch.lower,lt_max_iff,and_or_left]
  rw [he]
  have hu := opening_open hf
  have hv := opening_open hg
  exact le_antisymm (q.horizontal.join (t := 0) (hu.union hv) hu hv fun _ hz _ => hz)
    (join_le.mpr ⟨q.planar.isotone subset_union_left,q.planar.isotone subset_union_right⟩)

theorem upper_join (hf : Roof f) (hg : Roof g) (hfg : ∀ x, 0 < f x → g x = 0) :
    join (planeNet G.net (Notch.upper (fun x => max (f x) (g x)) 0))
      (planeNet G.net (opening f)) = planeNet G.net (Notch.upper g 0) := by
  refine le_antisymm (join_le.mpr ⟨q.planar.isotone ?_,q.planar.isotone ?_⟩)
    (Lower.Scale.removable q.rigid q.horizontal hf (upper_open hg _)
      (upper_open (hf.join hg) _) (opening_open hf) ?_)
  · intro z hz
    change g z.re - 0 < z.im
    exact (sub_le_sub_right (le_max_right (f z.re) _) _).trans_lt hz
  · intro z hz
    have hp : 0 < z.im := hz.1
    change g z.re - 0 < z.im
    rwa [hfg _ (hp.trans hz.2),sub_zero]
  · intro z hz hn
    rcases hn.lt_or_gt with h | h
    · exact .inr ⟨upper_half hg hz,h⟩
    · change g z.re - 0 < z.im at hz
      exact .inl (show max (f z.re) (g z.re) - 0 < z.im by
        rw [sub_zero] at hz ⊢
        exact max_lt h hz)

theorem rejoin (hf : Roof f) :
    join (planeNet G.net (Notch.upper f 0)) (planeNet G.net (opening f)) = G.net.cut 0 := by
  have hi := upper_half hf
  have hs := Notch.Removable.split (Lower.Scale.removable q.rigid q.horizontal) hf (open_above _) Subset.rfl
  rw [inter_eq_self_of_subset_right hi] at hs
  rw [← planeNet_above_zero]
  exact le_antisymm (join_le.mpr ⟨q.planar.isotone hi,q.planar.isotone inter_subset_left⟩) hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Thin
