module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Mirror.Read

/-! Read a paired physical word table by successive one-side measurements and two explicit exchanges of the same reflection form. -/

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

theorem both {ψ : Mass F b →L[ℝ] Mass F b →L[ℝ] ℝ}
    (hq : q ≤ u) (x y : Fin n → A)
    (hf : Measurable f) (hz : Measurable z)
    (hx : ∀ ω, f (H₀ ω) = ∏ i, (T.law (w i ω)).mass (x i))
    (hy : ∀ ω, z (H₀ ω) = ∏ i, (T.law (w i ω)).mass (y i))
    (h₁ : ∀ {k : ℕ} (M : Layout F u b k), Occupied.Exterior.Inside D₀ B M →
      ∀ p : Fin k → Letter.Period.Magnetic.Initial.Polynomial q,
        Occupied.Exterior.Admits D₀ B θ o hA hu (ψ.flip (M.product θ hA hu (fun i => (p i).mass g hw))))
    (h₂ : Occupied.Exterior.Admits D₀ B θ o hA hu (ψ (L.product θ hA hu (fun i => X S.op.base (x i)))))
    (he : ∀ {k j : ℕ} (M : Layout F u b k) (H : Layout F u b j)
      (hM : Occupied.Exterior.Inside D₀ B M) (hH : Occupied.Exterior.Inside D₀ B H)
      (p : Fin k → Letter.Period.Magnetic.Initial.Polynomial q)
      (d : Fin j → Letter.Period.Magnetic.Initial.Polynomial q),
        ψ (M.product θ hA hu (fun i => (p i).mass g hw))
          (H.product θ hA hu (fun i => (d i).mass g hw)) =
            J₀ (polynomial Δ (unpack hk₀ hM) hq p) (polynomial Δ (unpack hk₀ hH) hq d)) :
    ψ (L.product θ hA hu (fun i => X S.op.base (x i)))
      (L.product θ hA hu (fun i => X S.op.base (y i))) = J₀ f z := by
  have hs (a : Fin n → A) : Letter.Period.Magnetic.Initial.Moments (μ₀)
      (fun ω => ∏ i, (T.law (w i ω)).mass (a i)) :=
    Letter.Period.Magnetic.Initial.Moments.prod _
      (X := fun i ω => (T.law (w i ω)).mass (a i))
      (fun i => (reader_moments _ T (a i)).view (hV i).preserves)
  have hx' : Letter.Period.Magnetic.Initial.Moments (μ₀) (f ∘ H₀) := by
    rw [Function.comp_def,funext hx]
    exact hs x
  have hy' : Letter.Period.Magnetic.Initial.Moments (μ₀) (z ∘ H₀) := by
    rw [Function.comp_def,funext hy]
    exact hs y
  rw [turn hP hQ hf hz hx'.square hy'.square]
  refine one S ρ hc hk ht hw ha hX hQ hP hg hr hcov hm hT hk₀ hL hV h₂ hq y hy hf hx' ?_
  intro j H hH a hv d
  have hd := polynomial_moments (unpack hk₀ hH) hq d hv hm
  have hm' := measurable_polynomial (unpack hk₀ hH) hq d Δ
  rw [turn hP hQ hm' hf hd.square hx'.square]
  refine one S ρ hc hk ht hw ha hX hQ hP hg hr hcov hm hT hk₀ hL hV (h₁ H hH d)
    hq x hx hm' hd ?_
  intro k M hM _ _ p
  exact he M H hM hH p d

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Mirror
end
