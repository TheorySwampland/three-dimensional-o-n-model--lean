module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Initial

/-! All actual exterior templates at all radii use a single cutoff and a single price. Finite table indices are taken only after fixing the actual stationary data. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior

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
open Network.Flow.Room (core_enclosure)
open Network.Flow.Mark (Book)
open Insertion.Tree.Route.Affine (Covariant)

local notation "K₀" => Insertion.Chain.pulse (density p w U ψ u)
local notation "J₀" => Jet ℂ n
local notation "U₀" => Network.Flow.Frame.unit

variable {κ : Type} [Fintype κ] {F : Frame κ} (b : Book κ)
    (hf : Fit F) (hp : Slot.Placement F (1/3)) (hebb : F.ends = b.ends)
    (hK : Covariant (Insertion.Chain.pulse (density p w U ψ u)))

include hf hp hebb in
theorem unit_decay (μ : Module.Dual ℝ J₀) (i : κ) :
    ∃ R C : ℝ, 1 ≤ R ∧ 0 ≤ C ∧ ∀ y : Point 2, R ≤ QFTInfra.Foundation.radius y →
      |μ (K₀ y (b.front J₀ U₀ i))| ≤ C * (QFTInfra.Foundation.radius y)⁻¹ ^ 6 := by
  refine front_unit b K₀ μ i hebb fun k => ?_
  have hh := core_enclosure hf hp (q := U₀) ⟨0,(zpow_zero _).symm⟩ k
  exact word_decay p w U hu hc hl (Flow.Mark.plain_interior hf hh.proper.legal
    (F.lowWord_plain k)) μ

include hf hp hebb hK in
theorem front_decay (D : Module.End J₀ (κ → J₀)) (μ : Module.Dual ℝ J₀) :
    ∃ R C : ℝ, 1 ≤ R ∧ 0 ≤ C ∧ ∀ (i j : κ) (g : Flow.Sphere), g.1 = 0 →
      ∀ y : Point 2, R*g.2.val ≤ QFTInfra.Foundation.radius y →
      |μ (K₀ y (b.front J₀ g i) * Book.entry D i j)| ≤
        C*g.2.val^3*(QFTInfra.Foundation.radius y)⁻¹^6 := by
  let L := fun d : κ × κ => μ.comp (LinearMap.mulRight ℝ (Book.entry D d.1 d.2))
  choose R C hR hC h using fun d : κ × κ => unit_decay p w U hu hc hl b hf hp hebb (L d) d.1
  obtain ⟨R₀,h₁⟩ := (Set.finite_range R).bddAbove
  obtain ⟨C₀,h₂⟩ := (Set.finite_range C).bddAbove
  refine ⟨max 1 R₀,max 0 C₀,le_max_left ..,le_max_left ..,fun i j g hg y hy => ?_⟩
  have h₃ : R (i,j) ≤ max 1 R₀ := (h₁ ⟨(i,j),rfl⟩).trans (le_max_right ..)
  have h₄ : C (i,j) ≤ max 0 C₀ := (h₂ ⟨(i,j),rfl⟩).trans (le_max_right ..)
  have hh := front_scale b K₀ (L (i,j)) i hK (h (i,j)) g hg y
    ((mul_le_mul_of_nonneg_right h₃ g.2.property.le).trans hy)
  exact hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₄ (pow_pos g.2.property 3).le) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior
end
