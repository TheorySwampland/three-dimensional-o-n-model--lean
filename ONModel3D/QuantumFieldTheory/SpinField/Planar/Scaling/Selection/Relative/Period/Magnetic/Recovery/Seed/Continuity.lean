module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Location
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Dilation

/-! Continuity of every real coordinate at a fixed ordinary exterior suffices to discard low modes of the displaced column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap unitTest)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet RealJet)
open Module MvPowerSeries Finset Filter
open LocalTest (regular)
open Selection.Return.Local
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

open Letter.Packet.Field.Low (Outer)
open Letter.Period.Magnetic.Short.Free (Fields)
open Magnetic.Germ (sample specialize)
open Network.Flow (Family Wide)
open Network.Flow.Mark.Book (Remote)
open Network.Flow.Slot (Mass Room)
open scoped Matrix

variable {a M} {n : ℕ} {he : Outer v} {z : Level s he 3} (p : Projection z)
    (w : Letter.Period.Neutral s) {α : ℝ} (U : Fields a α) (hn : n ≤ M)
    {φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n}
    {ψ : QuotientRing (Fin r) a.drift (M+1) →ₐ[ℝ] RealJet (n+1)}
    (heq : ∀ f, specialize φ f = Jet.project n (specialize ψ f))
    (u : Fin r → Jet ℂ n) {κ : Type} {F : Network.Flow.Frame κ} {η : Wide} {q : ℝ}
local notation "Q₀" => Letter.Period.Separated.Quotient a.drift M
local notation "π₀" => Letter.Period.Separated.project a.drift M
local notation "E₀" => Short.Cubic.embedding (J := Q₀) M U π₀ w


open Response (front front_continuous lower)
open Smooth (Available Label separated)
open Insertion (density source colorAt)
open Magnetic.Short (region locations)
open UniqueCFT.Rigidity.Profile (Vector)

theorem density_limit {O : Family} (ho : Network.Flow.Mark.Exterior O)
    (ha : Available s) (L : Module.Dual ℝ (Jet ℂ n)) :
    Tendsto (fun y => L (density p w U ψ u O y)) (𝓝 0) (𝓝 (L (density p w U ψ u O 0))) := by
  let t := region (locations O)
  let k := colorAt O
  let f (j : Fin r) : Fin (O.1+1) → Label s :=
    Fin.cons (Smooth.neutral p w j) (Short.Spin.label U.spectrum U.seed ∘ k)
  have hs : front 0 t ∈ separated (O.1+1) :=
    Fin.cons_injective_iff.mpr ⟨fun ⟨j,hj⟩ => ho.2.2 j hj,ho.2.1⟩
  let φ := Selection.Return.Local.Pair.jetRead a (M+1) (lower a (M+1) ψ)
  let A := L.comp (LinearMap.mulLeft ℝ (φ (Short.Cubic.factor (M+1) U O)))
  let readout (j : Fin r) := A.comp ((LinearMap.mulLeft ℝ (u j)).comp φ.toLinearMap)
  have he (y : Vector) :
      L (density p w U ψ u O y) =
        ∑ j, readout j (Smooth.kernel a (M+1) (f j) (front y t)) := by
    change A (source p w U.spectrum U.seed ψ u t k y) = _
    rw [Insertion.source_read,map_sum]
    rfl
  simp only [he]
  refine tendsto_finsetSum univ fun j _ => ?_
  exact ((Smooth.kernel_smooth a (M+1) ha (f j) (readout j)).continuousOn.continuousAt
    (Smooth.open_separated.mem_nhds hs)).tendsto.comp (front_continuous t).continuousAt.tendsto


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
