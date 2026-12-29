module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Path.Cost

/-! The ordinary projection and all lower-order contributions have
controlled moments. Actual low measurements recover the retained
part of each real slice up to these lower-order terms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band.Spectrum

open Critical Reference Module MvPowerSeries
open Reference.Action Reference.Action.Series
open Letter.Packet Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period.Mark.Shift (lift_level)
open Letter.Center (reading)
open LocalTest (regular)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Matrix

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ T d : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "I" => EnergyIndex v T d

open Finset
open Letter.Period (StationaryCoordinates)
open Meet.Restart.Layer (shiftMap shiftMap_zero)
open UniqueCFT.Rigidity.Arc (QuotientRing)

variable (V : Spectrum s T)
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)

open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band.Path (Priced Growth amount walk Ready)
open Letter.Period.Local.Control (Bound size_smul size_mono)
open Letter.Period.Mark
open Letter.Period.Mark.Slice (Order move move_apply order_move order_zero order_top)
open UniqueCFT.Rigidity.Arc (Jet)
open Meet.Reading.Orbit.Moment (size size_nonneg)

open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band.Path (Sized)
open Letter.Period.Local.Control (size_sub)

theorem ordinary_bound (k p : ℕ) (hp : 2 ≤ p) :
    Bound (fun y => size v.fixed k p (V.ordinary y).val) := by
  let X (e : ℝ) (i : EnergyIndex v T e) := term 0 ((V.layer e).column i)
  let g (e : ℝ) (i : EnergyIndex v T e) (y : regular v.fixed) :=
    energyReadings v T y i • X e i
  have h (e : ℝ) (i : EnergyIndex v T e) :
      Bound (fun y => size v.fixed k p (g e i y).val) := by
    have hJ : Bound (fun y => ‖energyReadings (d := e) v T y‖) :=
      energyReadings_controlled v T
    refine (hJ.smul (size_nonneg v.fixed k p (X e i).val)).mono fun y => ?_
    dsimp only [g]
    rw [size_smul,mul_comm]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ i) (size_nonneg ..)
  have hg (e : ℝ) : Bound (fun y => size v.fixed k p (∑ i, g e i y).val) :=
    (Bound.sum (fun i (_ : i ∈ univ) => h e i)).mono fun y =>
      Path.size_sum (v := v) univ (fun i => g e i y) k hp
  refine (Bound.sum (fun e (_ : e ∈ levels v T) => hg e)).mono fun y => ?_
  rw [ordinary_apply]
  exact Path.size_sum (v := v) _ (fun e => ∑ i, g e i y) k hp

theorem residual_start (L : Dual ℝ B) (k p : ℕ) (hp : 2 ≤ p) :
    ∃ G, Priced v M G ∧ ∀ u x, size v.fixed k p (V.residual a M L u 0 x).val ≤ G x := by
  have h := Path.size_read_priced (a.eval M) M L v k hp
  have h' := Path.read_priced (v := v) (a.eval M) M L (V.ordinary_bound k p hp)
  refine ⟨_,h.add h',fun u x => ?_⟩
  rw [residual,retained,trace,Path.walk_zero]
  exact size_sub k hp _ _

def allowed (γ : ℝ) (D : ℕ) (u : Site) (t : ℕ) (x : Test) : Prop :=
  V.Above a M γ x ∧ Ready m D u t

variable {γ : ℝ} {D : ℕ}

private theorem entry_growth (i : I) (L : Dual ℝ B) :
    Growth v M (b ^ (-γ)) (V.allowed a M γ D) (fun u t x => ‖V.value a M i L u t x‖) := by
  obtain ⟨n,G,hG,hG₀,h⟩ := V.value_cost a M γ i L
  exact ⟨n,G,hG,hG₀,fun u t x hx => h u t x hx.1⟩

def Lower (γ : ℝ) (D : ℕ) (L : Dual ℝ B) : Prop :=
  ∀ c ∈ (Jet.box (Fin r) M).erase 0,
    Sized v M (b ^ (-γ)) (V.allowed a M γ D)
      (trace a M (move L (a.eval M (monomial c 1))))
theorem ordinary_read (L : Dual ℝ B) (h : V.Lower a M γ D L) (i : I) :
    Growth v M (b ^ (-γ)) (V.allowed a M γ D)
      (fun u t x => ‖energyReadings v T (trace a M L u t x) i‖) := by
  let F (c : Fin r →₀ ℕ) (u t x) := (V.dual d).coefficient i c
    (trace a M (move L (a.eval M (monomial c 1))) u t x)
  have hF (c) (hc : c ∈ (Jet.box (Fin r) M).erase 0) :
      Growth v M (b ^ (-γ)) (V.allowed a M γ D) (fun u t x => ‖F c u t x‖) := by
    obtain ⟨k,p,hp,C,hC,hf⟩ := (V.dual d).controlled V.cutoff
      (level_range (level_mem i)).2 V.outside V.inside i c
    exact ((h c hc k p hp).smul hC).mono fun _ _ _ _ => hf _
  have hθ := rate_positive v γ
  refine (Growth.add hθ (V.entry_growth a M i L) (Growth.sum hθ hF)).mono fun u t x _ => ?_
  let z := ∑ c ∈ (Jet.box (Fin r) M).erase 0, F c u t x
  have hz : V.value a M i L u t x = energyReadings v T (trace a M L u t x) i + z :=
    V.entry_head a M i L (walk s u t x)
  refine le_trans ?_ (add_le_add le_rfl (norm_sum_le _ (fun c => F c u t x)))
  change _ ≤ _ + ‖z‖
  rw [hz]
  simpa only [add_sub_cancel_right] using
    norm_sub_le (energyReadings v T (trace a M L u t x) i + z) z

theorem retained_sized (L : Dual ℝ B) (h : V.Lower a M γ D L) :
    Sized v M (b ^ (-γ)) (V.allowed a M γ D) (V.retained a M L) := by
  have hθ := rate_positive v γ
  have hi (e : ℝ) (i : EnergyIndex v T e) :=
    Sized.of_smul hθ (V.ordinary_read a M L h i) (term 0 ((V.layer e).column i))
  refine (Sized.sum hθ (fun e (_ : e ∈ levels v T) =>
    Sized.sum hθ (fun i (_ : i ∈ univ) => hi e i))).congr fun u t x _ => ?_
  rw [retained,ordinary_apply]

theorem forcing_sized (L : Dual ℝ B) (h : V.Lower a M γ D L) :
    Sized v M (b ^ (-γ)) (V.allowed a M γ D) (V.forcing a M L) := by
  have hθ := rate_positive v γ
  have hs : Sized v M (b ^ (-γ)) (V.allowed a M γ D) (source a M L) :=
    Sized.sum hθ fun c hc => (h c hc).move (s := s) hθ c
  have hy := Sized.add hθ ((V.retained_sized a M L h).digit hθ) hs
  exact Sized.sub hθ hy (hy.comp V.ordinary_bound)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band.Spectrum
end
