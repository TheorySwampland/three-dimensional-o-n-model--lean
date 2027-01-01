module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Allowance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Center
import Mathlib.Tactic.Positivity

/-! A physical signed channel has its own retained coordinates and
its own normalization. The background and magnetic channels will use the
same measured point law and the same mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Chamber

open Filter
open scoped Topology Classical
open Network Network.Flow
open Calibration.High (Supply)
open Network.Eliminate (low)
open Network.Flow.Slot (Mass dimension)
open QFTInfra.Foundation (Point)
open Tower Channel
open Footprint Registration
open Mark.Orbit (push)
open Mixed (Graph)
open Letter.Period.Magnetic (N)
open Atlas (Cell)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u θ : ℝ} {η : Wide}
    [FiniteDimensional ℝ (low Q Δ p)] [FiniteDimensional ℝ (low Q Δ Δ)]
    (X : Supply κ Q Δ p d u η)
    (sp : Spectrum Q Δ) (hp : 0 ≤ p)
    {F : Frame κ} {M : Model F} {μ₀ : ℝ}
    {kit : Atlas.Column.Kit X.F u Δ η} {f : Atlas.Column.Selected X kit}
    (j : SeedPair M sp f μ₀) (ev : Coordinate.Even X)
    {n m b : ℕ} {R K H D c C k e σ : ℝ} {v : Table.Map X.F.Tone}

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000

local notation "E" => Mass X.F u
local notation "U" => low Q Δ p
local notation "B" => X.F.ratio.val
local notation "Z" => Table.Map X.F.Tone
local notation "d₀" => Coordinate.graph X sp ev
local notation "a₀" => Channel.center X sp ev
local notation "o₀" => Channel.full X sp ev
local notation "a₁" => Channel.minus X sp ev
local notation "f₀" => Measured.positive X sp hp a₀ o₀ j
local notation "f₁" => Measured.magnetic X sp hp a₁ j
local notation "h₊" => (show (1:ℝ)^2 = 1 by norm_num)
local notation "h₋" => (show (-1:ℝ)^2 = 1 by norm_num)

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {ε α γ : ℝ} {r : Cost k}
    (o : Projection.Section (Mass X.F u) W)
    (h : ε^2 = 1) (A : V →L[ℝ] low Q Δ p)
    (y : Tower.Course (Table.Map X.F.Tone) V W)

local notation "G" => N Graph
local notation "L" => Carrier.Common E

def blank (M : Model F) (n : ℕ) := M.raw (1/(n:ℝ)) Registration.vacuum

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem neg_blank (M : Model F) (n : ℕ) :
    Polarity.neg (blank M n) = blank M n := by
  have h : Mark.Orbit.polarity Mark.negative Registration.vacuum.word = 1 :=
    Finset.prod_eq_one fun i _ => Fin.elim0 i
  rw [blank,Polarity.neg_raw,h,one_smul]

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem blank_norm (M : Model F) (n : ℕ) : ‖blank M n‖ ≤ Real.exp M.loss := by
  rw [blank,Model.raw,Coupling.vacuum_price,norm_smul_of_nonneg (Real.exp_pos _).le]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (N.norm_dirac_le _)

def charge (M : Model F) := rate d₀ (Real.exp M.loss)

structure Mode (r : Cost k) (K H α γ : ℝ) (b n : ℕ) (v : Z) (e : ℝ) : Prop where
  bound : |α| ≤ 1
  exponent : 3 ≤ γ
  regular : Signed o (push Mark.negative) ε
  cost : ∀ x, ‖A x‖ = ‖x‖
  sign : ∀ x, Coordinate.spin sp p (A x) = ε • A x
  initial : ∀ x, o.push (y.j v x) = Measured.input X sp j v (A x)
  estimate : ∃ P ≥ (1:ℝ), Measured.Cover y b n v γ r.c r.C r.K e H P ∧
    ∀ (l : ℕ) (z : Point 2) (T : L →L[ℝ] L), Measured.Law X G n v K z T → Carrier.Blind T →
      Carrier.Aligned y.q y.s (y.T n v z) (α • transfer d₀ (blank M l) T o h)
        z ((b:ℝ)^(-γ)) r.c P ∧ Carrier.Blind (α • transfer d₀ (blank M l) T o h)

omit [FiniteDimensional ℝ (low Q Δ p)] [FiniteDimensional ℝ (low Q Δ Δ)] in
theorem radial_sign (a : ℝ) (ha : a^2 = 1)
    (x : (Coordinate.radial sp hp).space a) :
    Coordinate.spin sp p x.val = a • x.val := by
  have ht := (Coordinate.radial sp hp).sign a ha x.val
  rw [((Coordinate.radial sp hp).mem _ _).mp x.property] at ht
  exact ht

end Chamber

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
