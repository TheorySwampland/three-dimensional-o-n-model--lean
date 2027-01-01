module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Fine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Bridge.Letters

/-! Identify the local derivative with the fine-grid derivative at the same pair of jet orders. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full.Step

open Network Network.Flow Finset
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing realForm)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (read)
open Slot (Mass Room)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open MvPowerSeries Filter
open scoped Classical Topology
open Planar.Recovery.Letter
open Planar.Recovery.Letter.Restart.Symmetry (Group3 bits)
open Critical (Spacing)
open Letter.Period.Magnetic.Germ (specialize formal)
open Letter.Packet.Field (Model)
open Letter.Packet.Field.Low (Setup)
open Selection.Return.Local.Response (lower Moves)
open Selection.Return.Local.Pair (jetRead)
open Selection.Return.Local.Band (Spectrum)
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Stationary (Stable)
open Seed (Samples combine Seeded Aperture)
open Recovery.Local.Start (initial)

variable {κ A Θ : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] [Fintype Θ] [Fintype κ]
    {F : Network.Flow.Frame κ} {u q b Δ σ : ℝ} {n m r M : ℕ}
    {Q : FieldLaw 2} {v : Model Q Δ m (A × Tag.Bits)} {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    {S : Report.Step F u Δ σ m (A × Tag.Bits) Θ} (H : Report.Region S.grading u q S.r b)
    {ρ : Group3 →* Equiv.Perm A}
    {hn : n ≤ M} {ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n}
    {τ : QuotientRing (Fin r) a.drift (M+1) →ₐ[ℝ] RealJet (n+1)}
    {o : F.Tables} {y : (Fin r → ℝ) → Table.Map F.Tone}
    {U : Table.Map F.Tone → A × Tag.Bits → Mass F u} {Y : A × Tag.Bits → Mass F u}
    (C : Control S v.K (bits ρ) hn ψ o y)
    (C' : Control S v.K (bits ρ) (Nat.succ_le_succ hn) τ o y)
    (hb : S.Branch (Initial.Orbit.project (bits ρ)) Y U)
    (h : Room F q S.η (F.ratio.val^3)) (pN : Flow.Slot.Placement F q)
    (hW : Room F u S.η (F.ratio.val^3)) (pW : Flow.Slot.Placement F u)
    (T : Local.Link.Sheet hn ψ hW o y)
    (c : ℝ) (hc : Stable S (Initial.Orbit.project (bits ρ)) Y (initial hW pW c Δ) U)
    {v₀ s₀ : ℝ} {a₀ : Spacing} (h₁ : 1 < b)
    (ha : Aperture F q v₀ u s₀ (width m) a₀)
    (hp : ∀ i, s₀ ≤ ((layout S).scale i).val) (hs₀ : s₀ ≤ 1)
    {p t : ℕ} {X : Values n (Mass F q)}
    (hr : F.ratio.val^p = (width m:ℝ)) (ht : a₀.val = Seed.pitch m t)
    (hρ : v.U.letter = bits ρ)
    (w : Letter.Pattern (A × Tag.Bits)) (L : Module.Dual ℝ (Jet ℂ n))
    {w₀ : Neutral s} {u₀ : Fin r → Jet ℂ n} {W : Spectrum s 3} {N : ℕ}
    {G : Fin r → (↥(box N) → A × Tag.Bits) → MvPowerSeries (Fin r) ℝ}

local notation "P₀" => exteriorRead hn ψ S.protect S.region.small S.η o y
local notation "W₁" => localJet S H (bits ρ) hn ψ y (U ∘ y)
local notation "obs" => Cylinder.observation S.protect ha.margin.positive_outer S.region.small S.η o U

include h₁ hr ht hρ T hp hs₀ C C' hb hc pN in
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 5200 in
theorem join_response (hA : Agreement a obs y ψ)
    (heq : ∀ f, specialize ψ f = Jet.project n (specialize τ f))
    (hu : Moves a (M+1) w₀ τ u₀) (hG : Seeded a (M+1) w₀ W N G)
    (hX : Samples W₁ (box N) (combine a (M+1) τ u₀ G) h p t a₀ (width m) P₀ X)
    {D : Local.Word.Data n} {d : Jet ℂ n}
    (hD : Local.Bridge.Profile hn ψ τ h o y X D d)
    {l : ℕ} (hrat : F.ratio.val = (l:ℝ)) (hl : Odd l) (hl₀ : 1 < l) :
    L (RealJet.dot n (τ (a.eval (M+1) (Letter.Center.Test.words v.estimates s.dynamics.Q w)))) =
      L (RealJet.dot n (τ (read a.drift (M+1) (observed obs y w)))) := by
  have hz := a.experiment.zero
  have hj (z : Letter.Pattern (A × Tag.Bits)) : jetRead a (M+1) (lower a (M+1) τ)
      (a.eval (M+1) (Letter.Center.Test.words v.estimates s.dynamics.Q z)) =
      specialize ψ (formal (obs z ∘ y)) := by
    refine Eq.trans ?_ (congrArg Subtype.val (hA z))
    rw [StationaryCoordinates.eval,StationaryCoordinates.eval,atRoot_apply,atRoot_apply]
    exact (heq _).symm
  obtain ⟨x,hf⟩ := Seed.fine_cell a H C hb hc hz h₁ h ha hp hs₀ hr ht hρ w L hj hu hG hX
  have hv := Local.Bridge.inserted C C' H h₁ hb hz ha X hp hs₀ w L h pN hW pW T c hc
    hrat hl hl₀ hf hD
  exact C.balance H hb hc hz ha.margin X hp hs₀ w L C' hf hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full.Step
end
