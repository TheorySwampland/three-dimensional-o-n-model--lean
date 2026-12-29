module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Component
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Path.Bound

/-! The finite spectrum is triangular in energy and coefficient order.
Record the estimates for a fixed input energy before following the
higher-order equations along an arbitrary digit path. -/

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

theorem entry_priced (i : I) (L : Dual ℝ B) :
    Priced v M (fun x => ‖L (V.entry a M i x)‖) := by
  let F (c : Fin r →₀ ℕ) (x : Test) :=
    ‖(V.dual d).coefficient i c
      (Slice.read (a.eval M) M (move L (a.eval M (monomial c 1))) x)‖
  have h (c) : Priced v M (F c) :=
    Path.read_priced (v := v) (a.eval M) M _ (F := fun y =>
      ‖(V.dual d).coefficient i c y‖)
      ((V.dual d).controlled V.cutoff (level_range (level_mem i)).2 V.outside V.inside i c)
  refine (Priced.sum (fun c (_ : c ∈ Jet.box (Fin r) M) => h c)).mono fun x => ?_
  rw [entry_sum]
  exact norm_sum_le _ _

def Cost (γ : ℝ) (F : Site → ℕ → Test → ℝ) : Prop :=
  Growth v M (b ^ (-γ)) (fun _ _ => V.Above a M γ) (fun u t x => ‖F u t x‖)

def value (i : I) (L : Dual ℝ B) (u : Site) (t : ℕ) (x : Test) :=
  L (V.entry a M i (walk s u t x))

theorem rate_positive (v : Model Q Δ m A) (γ : ℝ) : 0 < (width m:ℝ)^(-γ) :=
  Real.rpow_pos_of_pos (zero_lt_two.trans v.wide) _

theorem rate_le (v : Model Q Δ m A) {γ : ℝ} (h : γ ≤ d) :
    (width m:ℝ)^(-d) ≤ (width m:ℝ)^(-γ) :=
  Real.rpow_le_rpow_of_exponent_le (one_lt_two.trans v.wide).le (neg_le_neg h)

section Estimate

variable {V a M} {γ : ℝ}
    {F G : Site → ℕ → Series (Fin r) (regular v.fixed) → ℝ}

theorem Cost.add (hF : V.Cost a M γ F) (hG : V.Cost a M γ G) :
    V.Cost a M γ (fun u t x => F u t x + G u t x) :=
  (Growth.add (rate_positive v γ) hF hG).mono fun _ _ _ _ => norm_add_le _ _

theorem Cost.zero :
    V.Cost a M γ (fun _ _ _ => 0) := by
  unfold Cost
  simp only [norm_zero]
  exact Growth.zero

theorem Cost.sum {κ : Type*} {U : Finset κ} {K : κ → Site → ℕ → Test → ℝ}
    (h : ∀ j ∈ U, V.Cost a M γ (K j)) :
    V.Cost a M γ (fun u t x => ∑ j ∈ U, K j u t x) := by
  let D (j : κ) (u t x) := ‖K j u t x‖
  unfold Cost at h ⊢
  refine (Growth.sum (rate_positive v γ) (F := D) h).mono fun u t x _ => ?_
  exact norm_sum_le _ _

theorem Cost.select {κ : Type*} {U : Finset κ} {K : κ → Site → ℕ → Test → ℝ}
    (h : ∀ j ∈ U, V.Cost a M γ (K j))
    (c : Site → ℕ → κ) (hc : ∀ u t, c u t ∈ U) :
    V.Cost a M γ (fun u t x => K (c u t) u t x) := by
  let D (j : κ) (u t x) := ‖K j u t x‖
  unfold Cost at h ⊢
  refine (Growth.sum (rate_positive v γ) (F := D) h).mono fun u t x _ => ?_
  exact single_le_sum (f := fun j => D j u t x) (fun _ _ => norm_nonneg _) (hc u t)

theorem Cost.congr (hF : V.Cost a M γ F) (h : ∀ u t x, V.Above a M γ x → F u t x = G u t x) :
    V.Cost a M γ G := by
  unfold Cost at hF ⊢
  exact hF.mono fun u t x hx => (congrArg norm (h u t x hx).symm).le

end Estimate
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band.Spectrum
end
