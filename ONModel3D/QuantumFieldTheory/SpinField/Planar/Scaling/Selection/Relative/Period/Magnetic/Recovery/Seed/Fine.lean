module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Discrete
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Even

/-! The mixed derivative of the actual stationary alphabet is the value of the fine-cell recurrence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open Network Network.Flow Finset
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open Slot (Mass Room)
open Placement (Layout)
open Recovery.Local (letter multiply)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open MvPowerSeries Filter
open scoped Classical Topology
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Symmetry
  (Group3 Signed)
open Full (layout probability derivative)
open Full.Step (Control localJet grid)
open Critical (Spacing)
open Magnetic.Germ (specialize formal)


open Letter.Packet.Field (Model)
open Letter.Packet.Field.Low (Setup)
open Selection.Return.Local.Response (lower Moves)
open Selection.Return.Local.Pair (jetRead)
open Selection.Return.Local.Band (Spectrum)

variable {κ A Θ : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] [Fintype Θ]
    {F : Network.Flow.Frame κ} {u q b γ Δ σ : ℝ} {n m r M : ℕ}
    {Q : FieldLaw 2} {v : Model Q Δ m A} {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    {S : Report.Step F u Δ σ m A Θ} (H : Report.Region S.grading u q S.r b)
    {ρ : Group3 →* Equiv.Perm A}
    {hn : n ≤ M} {ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n}
    {o : F.Tables} {y : (Fin r → ℝ) → Table.Map F.Tone}
    {U : Table.Map F.Tone → A → Mass F u} {Y V : A → Mass F u}
    (C : Full.Step.Control S v.K ρ hn ψ o y) (hb : S.Branch (Initial.Orbit.project ρ) Y U)
    (hc : Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Stationary.Stable
      S (Initial.Orbit.project ρ) Y V U)
    (hz : ∀ i, constantCoeff (a.drift i) = 0)
    {v₀ s₀ : ℝ} {a₀ : Spacing} (h₁ : 1 < b)
    (h : Room F q S.η γ) (ha : Aperture F q v₀ u s₀ (width m) a₀)
    (hp : ∀ i, s₀ ≤ ((layout S).scale i).val) (hs₀ : s₀ ≤ 1)
    {p t : ℕ} {X : Values n (Mass F q)}
    (hr : F.ratio.val^p = (width m:ℝ)) (ht : a₀.val = pitch m t)
    (hρ : v.U.letter = ρ)
    (w : Letter.Pattern A) (L : Module.Dual ℝ (Jet ℂ n))
    {w₀ : Neutral s}
    {τ : QuotientRing (Fin r) a.drift (M+1) →ₐ[ℝ] RealJet (n+1)}
    {u₀ : Fin r → Jet ℂ n} {W : Spectrum s 3} {N : ℕ}
    {G : Fin r → (↥(box N) → A) → MvPowerSeries (Fin r) ℝ}

local notation "P₀" => exteriorRead hn ψ S.protect S.region.small S.η o y
local notation "W₁" => localJet S H ρ hn ψ y (U ∘ y)
local notation "obs" => Cylinder.observation S.protect ha.margin.positive_outer S.region.small S.η o U
local notation "read₀" => fun c => specialize ψ (formal (obs c ∘ y))

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

include h₁ hr ht hρ in
theorem fine_cell
    (hl : ∀ c, jetRead a (M+1) (lower a (M+1) τ)
      (a.eval (M+1) (Letter.Center.Test.words v.estimates s.dynamics.Q c)) = (read₀) c)
    (hu : Moves a (M+1) w₀ τ u₀) (hG : Seeded a (M+1) w₀ W N G)
    (hX : Samples W₁ (box N) (combine a (M+1) τ u₀ G) h p t a₀ (width m) P₀ X) :
    ∃ x, Fine (C.measured H hb hc hz ha.margin X hp hs₀ w L) x
      (L (RealJet.dot n (τ (a.eval (M+1) (Letter.Center.Test.words v.estimates s.dynamics.Q w))))) := by
  have hf := flight a (M+1) τ u₀ hG C.realizes hl
  have hg (g : Signed (Fin 2)) z :
      combine a (M+1) τ u₀ G ((ρ (1,g)).symm ∘ z) = combine a (M+1) τ u₀ G z := by
    rw [← hρ]
    exact combine_signed a (M+1) τ u₀ hG g z
  exact ⟨_,measured_fine H C hb h₁ h ha hp hs₀ hc hz hX
    (lt_trans (by norm_num : (1:ℝ) < 2) v.wide) hr ht hf hg w L
    (contribution a (M+1) w₀ τ u₀ L w) (full a (M+1) w₀ τ u₀ L hu w)
    (limit a (M+1) w₀ τ u₀ hl hu hG L w)⟩


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
