module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Axis.Mixed.Ascent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Spin.Color

/-! The Ward law on mixed words yields similarity of all magnetic words in the separated stationary quotient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Axis.Mixed

open Selection.Return.Local Selection.Return.Local.Response

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet)
open Module MvPowerSeries Finset
open LocalTest (regular blend)
open Band.Path (amount amount_mono amount_nonneg pathRate pathRate_nonneg)
open Band (Frame Spectrum)
open Digit.Hole (ShiftedTail radius)
open Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)




open UniqueCFT.Rigidity.Arc (RealJet)
open UniqueCFT.Rigidity.Ward (flow dilation_scale)
open Letter.Packet.Field.Low (Outer)
open Letter.Packet.Field.Annulus.Symmetry (halfTurn)
open Smooth (Available Label Region separated)
open Short.Spin (Seed label Prepared turn_input rotate_odd)
open Letter.Period.Magnetic.Short (Cloud region)
open Letter.Period.Separated (project_surjective)
attribute [local instance] jetGroup jetSpace jetComplete

variable {a M} {n q : ℕ} {he : Outer v} {z : Level s he 3} {p : Projection z}
    {w : Letter.Period.Neutral s} {α : ℝ} {V : Spectrum s 3} {f : Seed v}
    {t : MvPowerSeries (Fin r) ℝ} (hp : Prepared a V f t α)
    {φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n}

local notation "Y" => labels p w (label V f)
local notation "Φ" => Pair.jetRead a M φ

include hp

theorem column_scale (s₀ : ℝ) (k : Fin 2) :
    flow (generator w t φ) s₀ (spin r n (Pi.single k 1)) =
      spin r n (Pi.single k (Real.exp (3*s₀) •
        Φ (a.eval M (Short.Power.character t b (Real.exp (-s₀)))))) := by
  rw [generator,← spin_flow,Axis.spin_flow φ t hp.base]
  refine congrArg _ (funext fun i => ?_)
  by_cases hi : i = k
  · subst i
    rw [Pi.smul_apply,Pi.smul_apply,Pi.single_eq_same,Pi.single_eq_same,smul_eq_mul,mul_one]
  rw [Pi.smul_apply,Pi.smul_apply,Pi.single_eq_of_ne hi,Pi.single_eq_of_ne hi,smul_zero,smul_zero]

set_option maxHeartbeats 600000 in
theorem scale_many (h : Laws p w V f t φ)
    (k : Fin (q+2) → Fin 2) (x : Cloud (q+2)) (hx : Function.Injective x) (s₀ : ℝ) :
    Φ (Smooth.kernel a M (label V f ∘ k) (region (Real.exp s₀ • x))) =
      Φ (a.eval M (Short.Power.character t b (Real.exp (-s₀))))^(q+2) *
        Φ (Smooth.kernel a M (label V f ∘ k) (region x)) := by
  let X := Φ (a.eval M (Short.Power.character t b (Real.exp (-s₀))))
  let c := fun i => spin r n (Pi.single (k i) 1)
  have hv : flow (generator w t φ) s₀ ∘ c = fun i =>
      spin r n (Pi.single (k i) (Real.exp (3*s₀) • X)) :=
    funext fun i => column_scale hp s₀ (k i)
  have hd := dilation_scale (h q) (fun _ hy => joint_at a M Y φ hp.available
    (region_separated (q := q+2) ▸ hy)) (x := region x)
    ((region_injective _).mpr hx) c s₀
  rw [hv,magnetic p w V f φ (region x) k (fun _ => Real.exp (3*s₀) • X),
    prod_const,card_univ,Fintype.card_fin] at hd
  have hc : mixed a M Y φ (q+2) (Real.exp s₀ • region x) c =
      Φ (Smooth.kernel a M (label V f ∘ k) (region (Real.exp s₀ • x))) := by
    have hy := magnetic p w V f φ (Real.exp s₀ • region x) k (fun _ => 1)
    rw [prod_const_one,one_mul] at hy
    exact hy
  rw [← hc,hd,smul_pow,smul_mul_assoc,smul_smul,← Real.exp_natCast_mul,← Real.exp_add,
    show -(3*((q+2:ℕ):ℝ))*s₀ + ((q+2:ℕ):ℝ)*(3*s₀) = 0 by ring,Real.exp_zero,one_smul]

theorem single_zero (M : ℕ) (k : Fin 1 → Fin 2) (x : Cloud 1) :
    Smooth.kernel a M (label V f ∘ k) (region x) = 0 := by
  have hd := hp.lower.trans hp.upper
  have hh := Short.Spin.kernel_turn a M hp.available halfTurn rfl
    (label V f ∘ k) (label V f ∘ k) (fun _ => -1)
    (fun i => turn_input a M V f hp.available hd halfTurn (k i) (k i) (-1)
      (by rw [rotate_odd a M V f hd,neg_one_smul])) (x := x) (fun _ _ _ => Subsingleton.elim ..)
  rw [Fin.prod_univ_one] at hh
  have hz : (2:ℝ) • Smooth.kernel a M (label V f ∘ k) (region x) = 0 := by
    rw [two_smul,← eq_neg_iff_add_eq_zero]
    exact hh.trans (neg_one_mul (Smooth.kernel a M (label V f ∘ k) (region x)))
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

theorem arc_scale (h : Laws p w V f t φ) (k : Fin q → Fin 2) (x : Cloud q)
    (hx : Function.Injective x) (d : Spacing) :
    Φ (a.eval M (Short.Power.character t b d.val))^q *
      Φ (Smooth.kernel a M (label V f ∘ k) (region (d.val • x))) =
      Φ (Smooth.kernel a M (label V f ∘ k) (region x)) := by
  match q with
  | 0 =>
    rw [pow_zero,one_mul,show d.val • x = x from Subsingleton.elim ..]
  | 1 => rw [single_zero hp,single_zero hp,map_zero,mul_zero]
  | q+2 =>
    have h₁ := scale_many hp h k x hx (Real.log d.val)
    rw [Real.exp_neg,Real.exp_log d.property] at h₁
    have ht : 0 < constantCoeff t := by
      rw [hp.base]
      exact Real.rpow_pos_of_pos (one_pos.trans (Smooth.base_one v)) _
    rw [h₁,← mul_assoc,← mul_pow,← map_mul,← map_mul,
      ← Short.Power.product t b ht d.property (inv_pos.mpr d.property),
      mul_inv_cancel₀ d.property.ne',Short.Power.one,map_one,map_one,one_pow,one_mul]

theorem separated_scale (h : ∀ n ≤ M, ∀ φ : B →ₐ[ℝ] RealJet n, Laws p w V f t φ)
    (k : Fin q → Fin 2) (x : Cloud q) (hx : Function.Injective x) (d : Spacing) :
    let π := Letter.Period.Separated.project a.drift M
    π (a.eval M (Short.Power.character t b d.val))^q *
      π (Smooth.kernel a M (label V f ∘ k) (region (d.val • x))) =
      π (Smooth.kernel a M (label V f ∘ k) (region x)) := by
  intro π
  refine Letter.Period.Separated.ext fun n hn φ => Subtype.ext ?_
  rw [map_mul,map_pow]
  exact arc_scale hp (h n hn φ) k x hx d

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Axis.Mixed
end
