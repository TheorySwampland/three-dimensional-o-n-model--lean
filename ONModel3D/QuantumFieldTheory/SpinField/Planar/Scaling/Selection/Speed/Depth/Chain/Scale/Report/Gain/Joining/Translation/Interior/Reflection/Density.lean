module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Gauge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Reflection.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior.Word

/-! Reflect the actual insertion density with its magnetic normalization, including the zero response of the empty template. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Reflection

open Selection.Letter.Period.Magnetic Selection.Letter.Period.Magnetic.Insertion
open Selection.Return.Local Selection.Return.Local.Response
open Letter.Period.Magnetic.Axis Letter.Period.Magnetic.Axis.Mixed
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup Outer)
open Letter.Period (StationaryCoordinates)
open Letter.Period.Magnetic.Short (Cloud locations)
open Letter.Period.Magnetic.Short.Free (Fields)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet RealJet)
open QFTInfra.Foundation (Point)
open Acceleration.Start.Conformal (active active_rule active_continuous prepend jetContinuousMul)
open scoped Classical Topology

attribute [local instance] jetGroup jetSpace jetComplete jetContinuousMul

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r n q M : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {he : Outer v} {z : Level s he 3} (p : Projection z) (w : Letter.Period.Neutral s)
    {α : ℝ} (U : Fields a α) {ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1)}
    {u : Fin r → Jet ℂ n} (hu : Moves a M w ψ u) (hc : U.seed.Cubic)
    (hl : Laws p w U.spectrum U.seed U.ratio (Selection.Return.Local.Response.lower a M ψ))

set_option maxHeartbeats 1700000
set_option maxRecDepth 4096

include hu hc hl

open Network Network.Flow
open Critical (Spacing)
open Exterior (reflected)
open Spherical.Atlas (factorAt)
local notation "K₀" => density p w U ψ u
local notation "Φ" => Selection.Return.Local.Pair.jetRead a M
  (Selection.Return.Local.Response.lower a M ψ)
local notation "χ" => (Φ) ∘ U.charge M
local notation "I₀" => active p w U ψ u
variable {O : Flow.Family} {x y : Point 2}

theorem reflect_active (k : Fin q → Fin 2) {z₀ : Cloud q} (hz : Function.Injective z₀)
    (hx : x ∉ Set.range z₀) (hy : y ∉ Set.range z₀) (hne : y ≠ x) :
    I₀ k z₀ y = (QFTInfra.Foundation.radius (y-x))⁻¹^6 •
      ((∏ i, χ (factorAt (z₀ i - x))) *
        I₀ k (reflected z₀ x) (UniqueCFT.Kelvin.inv (y-x))) := by
  cases q with
  | zero =>
    rw [active,active,vacant_any p w U hu,vacant_any p w U hu,mul_zero,smul_zero]
  | succ q =>
    simpa only [prepend,Fin.cons_zero,Fin.cons_succ,Function.comp_apply] using
      Exterior.reflected_value (active_rule p w U hu hc hl k) hz hx hy hne

theorem reflect_density (ho : Function.Injective (locations O)) (hx : x ∉ Set.range (locations O))
    (hy : y ∉ Set.range (locations O)) (hne : y ≠ x) (σ : Spacing) :
    K₀ O y = (QFTInfra.Foundation.radius (y-x))⁻¹^6 •
      (factor χ O x σ * K₀ (imageWord O x σ) (UniqueCFT.Kelvin.inv (y-x))) := by
  have hχ := U.character M Φ
  have hf : Φ (Short.Cubic.factor M U O) *
      (∏ i, χ (factorAt (locations O i - x))) =
      factor χ O x σ * Φ (Short.Cubic.factor M U (imageWord O x σ)) := by
    simp only [Short.Cubic.factor,map_mul,map_pow,Short.units,map_prod]
    have hr := rebase hχ O x σ
    unfold Short.units at hr
    rw [mul_assoc]
    refine (congrArg ((Φ (U.norm M))^O.1 * ·) hr.symm).trans ?_
    rw [mul_left_comm]
    rfl
  change Φ (Short.Cubic.factor M U O) * I₀ (colorAt O) (locations O) y =
    _ • (factor χ O x σ *
      (Φ (Short.Cubic.factor M U (imageWord O x σ)) *
        I₀ (colorAt O) (reflected (locations O) x) (UniqueCFT.Kelvin.inv (y-x))))
  rw [reflect_active p w U hu hc hl _ ho hx hy hne,mul_smul_comm,
    ← mul_assoc,← mul_assoc,hf]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Reflection
end
