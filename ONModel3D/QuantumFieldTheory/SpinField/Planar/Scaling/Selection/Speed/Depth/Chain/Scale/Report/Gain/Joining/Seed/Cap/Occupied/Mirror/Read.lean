module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Mirror.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Mirror.Ground
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Mirror.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Exterior.Physical

/-! Replace every retained polynomial by the actual calibrated row on one side while the opposite compact observation is held unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Mirror

open Finset MeasureTheory Critical Reference Network Network.Flow
open Recovery.Layer.Match
open Equator.Rigid (normalizedLaw)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Report (Step)
open Letter.Period.Magnetic.Initial.Window (View)
open Letter.Period.Magnetic.Initial (reader_moments)
open Letter.Packet.Field (rebase)
open Letter.Packet.Field.Symmetry (Covariant)
open Letter.Packet.Sensor (step Approaches)
open Uniqueness.Rank.Radial.Wall.Read (gain)
open Network.Flow.Slot (Mass)
open Recovery.Letter.Restart.Symmetry (Group3)
open Occupied.Exterior (Admits)
open scoped Classical

variable {Q : FieldLaw 2} {Δ : ℝ} {m N R K₀ : ℕ} {v : Site}
    {κ A Θ : Type} [Fintype A] [Fintype Θ] {F : Frame κ}
    {σ u q b B : ℝ} {θ : Wide} {hA : 1 ≤ F.protect} {hu : u < 1/2}
    {o : F.Tables} (S : Letter.Period.Magnetic.Report.Step F u Δ σ m A Θ)
    {K : Channel (width m) A} (ρ : Group3 →* Equiv.Perm A)
    {g : Letter.Period.Magnetic.Initial.Layout F u q}
    {Y : A → Mass F u} {X : Table.Map F.Tone → A → Mass F u}
    {c : Spacing} {U T : Reader A}
    {n : ℕ} {L : Layout F u b n} {w : Fin n → Field 2 → Field 2}
    {f z : (Probe → ℝ) → ℝ}
local notation "P₀" => Letter.Period.Magnetic.Initial.Orbit.project (F := F) (u := u) ρ
local notation "D₀" => district m R v N K₀
local notation "μ₀" => normalizedLaw Q
local notation "H₀" => record Δ m R v N
local notation "J₀" => pair (normalizedLaw Q) Δ m R v N

variable (hc : Meet.Mixing.Interior K) (hk : S.weights.Realizes K S.mark S.r)
    (ht : S.η = θ) (hw : Letter.Period.Magnetic.Initial.Admissible F θ Δ)
    (ha : Precision.Visit.Advances S θ hA hu o K (Letter.Period.Magnetic.Initial.Orbit.project (F := F) (u := u) ρ))
    (hX : S.Branch (Letter.Period.Magnetic.Initial.Orbit.project (F := F) (u := u) ρ) ((Letter.Period.Magnetic.Initial.Orbit.project (F := F) (u := u) ρ) Y) X)
    (hQ : Stress.ConformalLaw Q Δ) (hP : Sphere.Positive Q Δ) (hg : 0 < gain Q)
    (hr : Letter.Period.Magnetic.Initial.Represents g θ Δ Y (rebase Q c U))
    (hcov : Covariant ρ (rebase Q c U))
    (hm : FirstZero.RegularLaw (normalizedLaw Q))
    (hT : ∃ W, T = rebase Q c W ∧
      Approaches (Q.map fun ω => c.val • ω) (fun n => (step Δ K)^[n] U) W)
    (hk₀ : 2 ≤ K₀) (hL : Occupied.Exterior.Inside (district m R v N K₀) B L)
    (hV : ∀ i, View (normalizedLaw Q) Δ (L.scale i) (L.center i) (w i))

include hc hk ht hw ha hX hQ hP hg hr hcov hm hT hk₀ hL hV

theorem one {ψ : Mass F b →L[ℝ] ℝ}
    (hψ : Occupied.Exterior.Admits D₀ B θ o hA hu ψ)
    (hq : q ≤ u) (x : Fin n → A)
    (hf : ∀ ω, f (H₀ ω) = ∏ i, (T.law (w i ω)).mass (x i))
    (hz : Measurable z)
    (hs : Letter.Period.Magnetic.Initial.Moments (μ₀) (z ∘ H₀))
    (he : ∀ {k : ℕ} (M : Layout F u b k) (hM : Occupied.Exterior.Inside D₀ B M)
      (a : Fin k → Field 2 → Field 2), (∀ i, View (μ₀) Δ (M.scale i) (M.center i) (a i)) →
      ∀ p : Fin k → Letter.Period.Magnetic.Initial.Polynomial q,
        ψ (M.product θ hA hu (fun i => (p i).mass g hw)) =
          J₀ (polynomial Δ (unpack hk₀ hM) hq p) z) :
    ψ (L.product θ hA hu (fun i => X S.op.base (x i))) = J₀ f z := by
  have hh : Occupied.Exterior.Reads D₀ B θ hA hu ψ Δ (μ₀) g hw
      (z ∘ other Δ m R v N) := by
    intro k M hM a hv p
    rw [he M hM a hv p]
    exact integral_congr_ae (.of_forall fun ω => congrArg (· * _)
      (polynomial_record (unpack hk₀ hM) hq p hv ω))
  have hx := Occupied.Exterior.calibrated S hψ hc hk ρ ht hw ha hX
    (Sphere.conformal_map hQ _) hg hr hcov hm hT (moments hP hQ hz hs) hh
  exact (hx _ L hL w hV x).trans (integral_congr_ae
    (.of_forall fun ω => congrArg (· * _) (hf ω).symm))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Mirror
end
