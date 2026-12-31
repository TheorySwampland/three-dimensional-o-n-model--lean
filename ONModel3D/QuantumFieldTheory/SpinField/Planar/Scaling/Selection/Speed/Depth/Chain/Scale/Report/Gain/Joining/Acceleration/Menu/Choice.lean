module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu.Strong
import Mathlib.Tactic.Positivity

/-! A marked input is chosen only after the depth has
been fixed. Its amplitude is bounded away from zero and its
norm is bounded independently of that depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu

open Filter
open scoped Topology

open Critical Network Network.Flow
open Network.Flow.Slot (Mass Room Placement Local scale)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed nearest phase phase_mem)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Recovery.Layer.Match
open Letter.Period.Magnetic.Packing (Grid)
open Letter.Period.Magnetic.Placement (Layout)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u γ r : ℝ} {η : Wide} {h : Room F u η γ}
    {m j n : ℕ}

variable {A : Type} [Fintype A] {Δ σ : ℝ}

open Recovery.Letter (Word)
open Finset
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]

open Network.Eliminate (low)
open Calibration.High (Supply)
open Equator.Rigid (normalizedKernel)
open Mobius.Table (Clean state stretch)
open Mobius (Inner)
variable [MeasurableSpace κ] [DiscreteMeasurableSpace κ] {Q : FieldLaw 2}
    {p d : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    (X : Supply κ Q Δ p d u η)

local notation "W" => Mass X.F u
local notation "L" => low Q Δ p


open Letter.Period.Magnetic.Report (Replacement colors)
open Support (Space)
variable {θ : Wide} {β w e : ℕ} {H ε C : ℝ}
    {R : Replacement X.F u Δ σ} {mark : Fin 2 → A → ℝ}

structure Bounded (R : Replacement F u Δ σ) (mark : Fin 2 → A → ℝ)
    (ε H : ℝ) (y : A → Mass F u) : Prop where
  positive : 0 < σ
  lower : 0 < ε
  upper : 0 < H
  signal : ε ≤ |R.scalar mark R.base y|
  vector : ‖y‖ ≤ H

variable {Y : A → Mass X.F u}

def constant (hY : Bounded R mark ε H Y) : Signal A X.F u Δ σ where
  R := R
  mark := mark
  input _ := Y
  positive := hY.positive
  amplitude := ⟨ε,hY.lower,.of_forall fun _ => hY.signal⟩
  bounded := by
    have hu := hY.upper
    refine ⟨‖colors (F := X.F) (u := u) mark‖ * H+1,by positivity,
      .of_forall fun _ c => ?_⟩
    exact (norm_le_pi_norm _ _).trans (((colors mark).le_opNorm_of_le hY.vector).trans
      (le_add_of_nonneg_right zero_le_one))

def sequence (Z : ℕ → A → W) (hZ : ∀ i, Bounded R mark ε H (Z i)) :
    Signal A X.F u Δ σ where
  R := R
  mark := mark
  input := Z
  positive := (hZ 0).positive
  amplitude := ⟨ε,(hZ 0).lower,.of_forall fun i => (hZ i).signal⟩
  bounded := by
    have hu := (hZ 0).upper
    refine ⟨‖colors (F := X.F) (u := u) mark‖ * H+1,by positivity,
      .of_forall fun i c => ?_⟩
    exact (norm_le_pi_norm _ _).trans (((colors mark).le_opNorm_of_le (hZ i).vector).trans
      (le_add_of_nonneg_right zero_le_one))

def probeCost (R : Replacement F u Δ σ) (mark : Fin 2 → A → ℝ) (ε : ℝ)
    (j n k : ℕ) :=
  let c := ‖Signal.units F j n Δ‖ * (|R.factor R.base ^ k| / ε) * ‖mark‖
  ∑ i : κ, ∑ a, ‖F.ends.right i a‖ * ∏ _ : Fin (F.ends.inner a).size, c

theorem cost_constant (hY : Bounded R mark ε H Y) (q : Room X.F u θ (X.F.ratio.val^3))
    (r : ℝ) (m j n k : ℕ) (z : Word A m) :
    ‖((constant X hY).reading q r m j n 0 k).probe z‖ ≤ probeCost R mark ε j n k := by
  let s := constant X hY
  let c := ‖Signal.units X.F j n Δ‖ * (|R.factor R.base ^ k| / ε) * ‖mark‖
  have he := hY.lower
  have hs (i : Fin 2) (a : A) : ‖s.scalar j n 0 k i a‖ ≤ c := by
    rw [Signal.scalar,norm_mul,norm_mul]
    refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      ((norm_le_pi_norm _ _).trans (norm_le_pi_norm mark i)) (norm_nonneg _) (by positivity)
    rw [Real.norm_eq_abs,Signal.factor,abs_div]
    exact div_le_div_of_nonneg_left (abs_nonneg _) he hY.signal
  refine fold_bound X.F (fun a => ∏ _ : Fin (X.F.ends.inner a).size, c)
    (fun i => s.weight r m j n 0 k (X.F.ends.inner i) z) fun i => ?_
  rw [Signal.weight,norm_prod]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ _ => hs _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu
end
