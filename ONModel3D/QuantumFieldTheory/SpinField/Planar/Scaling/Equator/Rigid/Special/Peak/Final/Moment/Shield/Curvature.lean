module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Shield.Reserve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A positive common interior controls the cost of changing a distant cutoff and the two individual costs of the separated pair. -/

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
variable {z : Site} {l K U ε : ℝ} {n : ℕ} {X Y : Observable}

theorem exterior (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hF : ℱ ⊆ primaryLaws ν S p) (hc : IsCompact ℱ) (hb : 0 < b) (m : ℕ) :
    ∃ W₀ ≥ (1:ℝ), ∃ C > (0:ℝ), ∃ O, IsOpen O ∧ ℱ ⊆ O ∧ ∃ N, Exterior ν S p O b C W₀ m N := by
  obtain ⟨D,hD,C,hC,O,ho,hi,N,hs⟩ := supply hν hS hp hF hc hb (2*m)
  obtain ⟨K,P,hK⟩ := Shield.packing ν
  have hK₀ := hK.pos
  refine ⟨100000000*D^2,by nlinarith only [hD],(K+2)*C*100000000^m,by positivity,
    O,ho,hi,1+P+N,?_⟩
  intro F z f g l W hν' hW ht hρ hρ' hl htiny hz hn hv hc hf hg h he hd
  have h₁ : 1 ≤ l*exp F.t := le_trans (by exact_mod_cast (show 1 ≤ 1+P+N by omega)) hn
  have hsmall : Small F l := ⟨hl,htiny,h₁⟩
  have hP : P ≤ ⌈8*l*exp F.t⌉₊ := by
    apply (Nat.cast_le (α := ℝ)).mp
    refine (Nat.cast_le.mpr (by omega : P ≤ 1+P+N)).trans
      (hn.trans (le_trans ?_ (Nat.le_ceil _)))
    linarith only [h₁]
  have hN : (N:ℝ) ≤ exp F.t :=
    (Nat.cast_le.mpr (by omega : N ≤ 1+P+N)).trans
      (hn.trans (mul_le_of_le_one_left (exp_pos _).le (by linarith only [htiny])))
  let r := √W / 10000
  have hW₀ : 0 ≤ W := (by positivity : (0:ℝ) ≤ 100000000*D^2).trans hW
  have hw : W = 100000000*r^2 := by unfold r; rw [div_pow,sq_sqrt hW₀]; ring
  have hr : D ≤ r := (le_div_iff₀ (by norm_num : (0:ℝ) < 10000)).mpr
    (le_sqrt_of_sq_le (by linarith only [hW]))
  have hr₁ := hD.trans hr
  have hr₀ := zero_lt_one.trans_le hr₁
  have hr' : 100*√W = 1000000*r := by unfold r; ring
  have hν₀ : IsFreeBoundaryState betaChi F.ν := by rwa [hν']
  have ha : Field F f f 0 := ⟨hν₀,hρ,hρ',hf,hf,h,le_rfl,fun _ _ => rfl⟩
  have hb' : Field F g g 0 := ⟨hν₀,hρ,hρ',hg,hg,h.trans he,le_rfl,fun _ _ => rfl⟩
  have hc' : ∀ y, dist y 0 ≤ W/4 → b ≤ f y :=
    fun y hy => hc y (by rwa [dist_zero_right] at hy)
  rw [hr',← width_price K C m hr₀ hw]
  constructor
  · intro hlarge
    have hh : 4*r*16+3 ≤ W/4 := by nlinarith only [hr₁,hw]
    have hcost : C/r^(2*m) ≤ (K+2)*(C/r^(2*m)) :=
      le_mul_of_one_le_left (by positivity) (by linarith only [hK₀])
    exact ⟨distant ha hsmall hr₁ (hs.wall ha hν' ht hN hv (by norm_num) hr hh hc') hlarge hcost,
      distant hb' hsmall hr₁ (hs.wall hb' hν' ht hN hv (by norm_num) hr hh
        (fun y hy => (hc' y hy).trans (he y))) hlarge hcost⟩
  intro hclose X Y U hx hy hx'
  have hw' := hs.wall ha hν' ht hN hv (show 1 ≤ 2000000*r by linarith only [hr₁])
    hr (by nlinarith only [hr₁,hw]) hc'
  obtain ⟨t,R,d,hw'',he'⟩ := common_side hw' hr₁ hw hclose hsmall hρ hρ' hd
  exact (product_change hw'' hν₀ hρ hf hg h he he' hK hP hl h₁ hz hx hy hx').trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Shelter
end
