module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Law.Pairing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Vector

/-! Remote plane outputs have strong derivatives in all three
directions after any positive extra heat time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Law

open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion Translation)
open UniqueCFT.Geometry.Pulse (plane)
open Thermal.Dose.Transport.Physical (Heats unitRadial)
open Thermal.Dose.Transport.Physical renaming radial → evolve
open Equator.Peak.Wall.Width (output output_injective)
open WallFilter.Action (Acts Moves)
open Cone (Rate)
open Filter Set
open scoped InnerProductSpace Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {M : Translation H} {x y z w : H} {a d e t : ℝ}
local notation "T" => unitRadial J l p

variable {L : Ladder (layer (unitRadial J l p))} {i j : Fin 3}

open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (ofSpaceTime)
open UniqueCFT.Diamond.Domain (TubeAxis vertical)
open UniqueCFT.Entropy.Pressure (heat)
open UniqueCFT.Cap (rotate)
open Axis.Dilation (Space Future Continues along rotate_apply)
open Cone (split_clock turned_sum turned_sub plusRay minusRay domain)
open Equator.Peak.Wall.Width (output_propagate)

/-- Smoothness only on planes strictly later than the base. -/
structure Smooth (M : Translation H) (p : ℝ → H →L[ℂ] H) : Prop where
  first : ∀ t > (0:ℝ), ∀ x, ∃ y, Moves M (plane Complex.I) (p t x) y
  second : ∀ t > (0:ℝ), ∀ x, ∃ y, Moves M (plane 1) (p t x) y
  time : ∀ a t : ℝ, a < t → ∀ x, ∃ y, HasDerivAt (fun s => p (s-a) x) y t

omit [CompleteSpace H] in
private theorem derivative (A : TubeAxis H) (ht : a < t) (x : H) :
    ∃ y, HasDerivAt (fun s => heat A (s-a) x) y t := by
  have hz : 0 < (vertical (t-a)).im := by simpa using sub_pos.mpr ht
  have hd := ((A.upper x).hol.differentiableAt
    ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz)).hasDerivAt
  have hv : HasDerivAt (fun s : ℝ => vertical (s-a)) Complex.I t := by
    have hu := Complex.ofRealCLM.hasDerivAt.scomp t ((hasDerivAt_id' t).sub_const a)
    simpa [Function.comp_def,vertical] using! hu.mul_const Complex.I
  have hm := hd.scomp_of_eq t hv rfl
  exact ⟨_,hm⟩

theorem smooth {G : Ground H} {V : ℝ → Motion H} (S : Space G M V) : Smooth M (heat S.clock) := by
  have horiz (θ t : ℝ) (ht : 0 < t) (x : H) :
      ∃ y, Moves M (plane ⟨Real.sin θ,Real.cos θ⟩) (heat S.clock t x) y := by
    have hp : Future M plusRay := by
      convert S.future_null 0 using 1
      ext <;> norm_num [plusRay,rotate_apply,ofSpaceTime]
    have hn : Future M minusRay := S.future_minus
    obtain ⟨A,hA⟩ := S.future_turn hp θ
    obtain ⟨B,hB⟩ := S.future_turn hn θ
    have ha : Continues A (along M (rotate θ plusRay)) := hA
    have hb : Continues B (along M (rotate θ minusRay)) := hB
    have hf := split_clock ha hb (C := S.clock) (by rw [turned_sum]; exact S.clock_continues)
    have hu : heat S.clock t x ∈ domain (heat S.clock) :=
      (Cone.branch S.clock_continues).smooth t ht x
    rw [← turned_sub]
    exact ⟨_,Cone.along_difference ha hb (hf.first_domain hu) (hf.second_domain hu)⟩
  constructor
  · simpa only [Real.sin_zero,Real.cos_zero,show (⟨0,1⟩ : ℂ) = Complex.I from rfl] using horiz 0
  · simpa only [Real.sin_pi_div_two,Real.cos_pi_div_two,show (⟨1,0⟩ : ℂ) = 1 from rfl] using
      horiz (Real.pi/2)
  exact fun _ _ ht => derivative S.clock ht

variable (hh : Heats J l p) (h : Acts M J l p L) (sm : Smooth M p)
    (ha : 0 < a) (ht : a < t)
include hh h sm ha ht

theorem along_first (x : H) : ∃ y,
    Moves M (plane Complex.I) (output J l p t (evolve J l p (a/t) x)) y ∧
    Pairing J l p L t 0 (evolve J l p (a/t) x) y := by
  have hv := sm.first _ (sub_pos.mpr ht) (output J l p a x)
  rw [output_propagate hh ha ht.le] at hv
  obtain ⟨y,hy⟩ := hv
  exact ⟨y,hy,first h (ha.trans ht) hy⟩

theorem along_second (x : H) : ∃ y,
    Moves M (plane 1) (output J l p t (evolve J l p (a/t) x)) y ∧
    Pairing J l p L t 1 (evolve J l p (a/t) x) y := by
  have hv := sm.second _ (sub_pos.mpr ht) (output J l p a x)
  rw [output_propagate hh ha ht.le] at hv
  obtain ⟨y,hy⟩ := hv
  exact ⟨y,hy,second h (ha.trans ht) hy⟩

theorem along_time (x : H) : ∃ y,
    HasDerivAt (fun s => output J l p s (evolve J l p (a/s) x)) y t ∧
    Pairing J l p L t 2 (evolve J l p (a/t) x) (-y) := by
  obtain ⟨y,hy⟩ := sm.time a t ht (output J l p a x)
  refine ⟨y,hy.congr_of_eventuallyEq ?_,normal hh h (ha.trans ht) ?_⟩
  · filter_upwards [lt_mem_nhds ht] with s hs
    exact (output_propagate hh ha (le_of_lt hs) _).symm
  rw [neg_neg,← output_propagate hh ha ht.le]
  refine hy.tendsto_slope_zero_right.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have he : t+s-a = s+(t-a) := by rw [add_comm t,add_sub_assoc]
  rw [he,hh.add _ _ (le_of_lt hs) (sub_pos.mpr ht).le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Law
end
