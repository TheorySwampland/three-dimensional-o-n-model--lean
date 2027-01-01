module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Shield.Placement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Shield.Fee
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The sensor perturbation has arbitrary algebraic decay on visits to the chosen primary neighborhood. The powers in the projected prices are unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Shelter

open Filter MeasureTheory Real Critical NonGaussian Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame CompactSource)
open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.Foundation (Point)
open Source.Cloud (leg)
open Source.Insertion (cov)
open scoped Classical
open Stress.Fixed.Construction.Response (mesh)
open Critical.Interaction hiding radius
open Rigid.Special (primaryLaws)
open Stress.Fixed.Gap.Report (unit)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {ℱ O : Set (FieldLaw 2)} {m N : ℕ} {b C W A r D : ℝ} {F : Frame}
    {x c : Point 2} {f g : Point 2 → ℝ}

theorem result (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hF : ℱ ⊆ primaryLaws ν S p) (hc : IsCompact ℱ) (hb : 0 < b) (m : ℕ) :
    ∃ C > (0:ℝ), ∃ O, IsOpen O ∧ ℱ ⊆ O ∧ ∃ N, Target ν S p O b C m N := by
  obtain ⟨D,hD,C,hC,O,ho,hi,N,hs⟩ := supply hν hS hp hF hc hb (2*m)
  obtain ⟨J,L,hJ⟩ := Shield.separation ν
  obtain ⟨K,P,hK⟩ := Shield.packing ν
  let U₀ := 2*J*(10000*D^2)^m
  let U₁ := (K+2)*C*10000^m
  have h₀ : 0 < U₀ := by
    have := hJ.pos
    have := zero_lt_one.trans_le hD
    unfold U₀
    positivity
  refine ⟨max U₀ U₁,h₀.trans_le (le_max_left ..),O,ho,hi,1+L+P+N,?_⟩
  intro F z x f g ω u v a l U W hν' hW hx ht hr hρ hl htiny hz hn ha hv hc hf hg h he hd hu
  have h' : Field F f g x := ⟨by rwa [hν'],hr,hρ,hf,hg,h,he,hd⟩
  have h₁ : 1 ≤ l*exp F.t := le_trans (by exact_mod_cast (show 1 ≤ 1+L+P+N by omega)) hn
  have hsmall : Small F l := ⟨hl,htiny,h₁⟩
  rcases le_or_gt W (10000*D^2) with hw|hw
  · have hL : (L:ℝ) ≤ l*exp F.t := le_trans (Nat.cast_le.mpr (by omega)) hn
    exact short h' hsmall hJ hL hz hu ha hW hw (le_max_left ..)
  have hP : P ≤ ⌈8*l*exp F.t⌉₊ := by
    apply (Nat.cast_le (α := ℝ)).mp
    refine (Nat.cast_le.mpr (by omega : P ≤ 1+L+P+N)).trans
      (hn.trans (le_trans ?_ (Nat.le_ceil _)))
    linarith only [h₁]
  have hN : (N:ℝ) ≤ exp F.t :=
    (Nat.cast_le.mpr (by omega : N ≤ 1+L+P+N)).trans
      (hn.trans (mul_le_of_le_one_left (exp_pos _).le (by linarith only [htiny])))
  obtain ⟨r,hr,hw⟩ := split_width hD hw.le
  obtain ⟨c,hc,hsmall',hlarge⟩ := hs.walls h' hν' ht hN hv hD hr hw hc
  have hr' := hD.trans hr
  have hr₀ := zero_lt_one.trans_le hr'
  exact large h' hsmall hK hP hz hu ha (div_nonneg hC.le (pow_pos hr₀ _).le)
    (charge K C r hr₀ hw (le_max_right ..)) hr' (hw.symm.le.trans hx) hc hsmall' hlarge

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Shelter
end
