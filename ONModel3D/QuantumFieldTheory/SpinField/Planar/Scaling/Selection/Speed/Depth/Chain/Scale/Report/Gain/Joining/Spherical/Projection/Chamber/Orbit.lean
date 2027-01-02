module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Mode
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Measured.Assembly
import Mathlib.Tactic.Positivity

/-! The two actual derivative rules on the orbit are precisely the
one-cell formula and the multi-cell estimate needed by the projected tower. -/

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

open Pressure.Grid (canvas)
open Pressure.Grid.Orbit (Step)
open Projection.Orientation (offset)

variable [CompleteSpace W]
    {a a₀' τ μ : ℝ} {ha : 0 ≤ a} {k₀ : ℕ} {B₀ p₀ δ R₀ Z₀ H₀ L₀ C₀ : ℝ}
    (B' : ∀ l, Cell l → W →L[ℝ] sheet ε)
    (hB : ∀ l i, ‖B' l i‖ ≤ H) (hk : 1 + H ≤ k)
    (t : Tower.Path b m r.c a₀' τ)
    (T : ∀ l, Pressure.Grid.Body (l*b) ha (Carrier.Common (Mass X.F u)) →L[ℝ]
      Pressure.Grid.Body l ha (Carrier.Common (Mass X.F u)))

local notation "V₀" => Carrier.State W (sheet ε)
local notation "sites" => field ha B' hB hk
local notation "send" => slope ha B' hB hk (split o h) α T
local notation "slot" => Step M E U


omit [FiniteDimensional ℝ (low Q Δ Δ)] in
theorem realized (hw : Mode X sp j ev o h A y r K H α γ b n v e)
    (hs : ∀ i : Fin m, let l := t.n i.succ
      ∃ s : slot l b ha k₀ c D B₀ p₀ δ R₀ Z₀ H₀ L₀ C₀,
        T l = s.derivative ∧ Recorded X v n K μ s)
    (hp₀ : M.exponent + γ ≤ p₀)
    (hex : (b:ℝ)^(M.exponent + γ) * Real.exp (-(1/8*(b:ℝ))) ≤ 1)
    (hD : 2*D*Real.exp δ ≤ r.D) :
    (∃ P, Measured.Cover y b n v γ r.c r.C r.K e H P) ∧
      Measured.Realized sites send t y n v γ μ := by
  obtain ⟨P,hP,hw₁,hw₂⟩ := hw.estimate
  refine ⟨⟨P,hw₁⟩,fun i => ?_,fun i => ?_⟩
  · let l := t.n i.succ
    obtain ⟨s,hT,hr⟩ := hs i
    let D₀ (x : Cell (l*b)) : V₀ →L[ℝ] V₀ :=
      α • transfer d₀ (blank M (l*b)) (s.w.point x) o h
    refine ⟨fun u j => localMap (B' (l*b)) (B' l) (u.child j) u (D₀ (u.child j)),
      fun u j x => ?_,fun u j => ?_⟩
    · have h₁ (z : L) : T l ((canvas (l*b) ha).inject ℝ (fun _ => L) {u.child j} z) =
          (canvas l ha).inject ℝ (fun _ => L) {u}
            (((s.w.point (u.child j)).comp (Coupling.subtractVacuum X M (l*b))) z) := by
        rw [show T l = s.derivative from hT,Recorded.point s hr,Cell.parent_child]
        rfl
      exact singleton ha B' hB hk (split o h) α T h₁ x
    have h₂ := hw₂ (l*b) _ _ (hr.law (u.child j)) (hr.blind (u.child j))
    rw [Cell.parent_child] at h₂
    exact local_aligned (B' (l*b)) (B' l) (u.child j) u (D₀ (u.child j)) hw₁
      s.w.positive hw.exponent (zero_le_one.trans hP) (hB _) (hB _) h₂.1 h₂.2
  intro l z hz hm w
  obtain ⟨s,hT,hr⟩ := hs i
  change Canvas.Column (reduce (canvas (l*b) ha) (canvas l ha) (split o h) (T l) α)
    (around l b 2) (r.D*(b:ℝ)^(-γ)) z w
  rw [show T l = s.derivative from hT]
  refine column (split o h) α (split_norm o h hw.regular.norm)
    (split_cost o h (hw.regular.contract Coordinate.preserves h)) ?_
    (s.column hp₀ hex hz hm _)
  have hd := s.m.positive
  exact (mul_le_of_le_one_left (by positivity) hw.bound).trans
    (mul_le_mul_of_nonneg_right hD (by positivity))

end Chamber

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
