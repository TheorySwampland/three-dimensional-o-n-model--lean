module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Conformal.Transport.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Axis.Mixed.Result

/-! The logarithmic flow on each magnetic column supplies exactly the height factor of the inversion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Axis.Mixed

open Selection.Return.Local Selection.Return.Local.Response
open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup Outer Inner)
open Letter.Period (StationaryCoordinates)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet RealJet)
open UniqueCFT.Rigidity.Ward (flow)
open MvPowerSeries Finset
open Band (Spectrum)
open Smooth (Available Label Region separated)
open Short.Spin (Seed label Prepared)
open Letter.Period.Magnetic.Short (Cloud region)
open QFTInfra.Foundation (Point radius)
open QFTInfra.CFT (inversion)
open Stress.Geometry (radius_pos)
open Moving (translated heights inverted carried)
open scoped Classical Topology

attribute [local instance] jetGroup jetSpace jetComplete

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {M n q : ℕ} {he : Outer v} {z : Level s he 3} {p : Projection z}
    {w : Letter.Period.Neutral s} {α : ℝ} {V : Spectrum s 3} {f : Seed v}
    {t : MvPowerSeries (Fin r) ℝ} (hp : Prepared a V f t α)
    {φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n}

local notation "Y" => labels p w (label V f)
local notation "Φ" => Pair.jetRead a M φ
local notation "β" => (width m:ℝ)

set_option maxHeartbeats 900000
set_option maxRecDepth 4096

def reciprocalMoment
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ) (V : Spectrum s 3) (f : Seed v) (t : MvPowerSeries (Fin r) ℝ)
    (k : Fin q → Fin 2) (x : Cloud q) :=
  (∏ i, a.eval M (Short.Power.character t β (radius (x i)^2)⁻¹)) *
    Smooth.kernel a M (label V f ∘ k) (region (inversion ∘ x))

include hp

theorem carried_column (p : Projection z) (w : Letter.Period.Neutral s)
    (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n) (k : Fin q → Fin 2)
    (x : Cloud q) (hx : ∀ i, x i ≠ 0) :
    carried (generator w t φ) (mixed a M (labels p w (label V f)) φ q)
      (fun i => spin r n (Pi.single (k i) 1)) (inverted x) (heights x) =
      Pair.jetRead a M φ (reciprocalMoment a M V f t k x) := by
  let L := Pair.jetRead a M φ
  let X := fun i => L (a.eval M (Short.Power.character t β (radius (x i)^2)⁻¹))
  have he (i : Fin q) :
      flow (generator w t φ) (heights x i) (spin r n (Pi.single (k i) 1)) =
        spin r n (Pi.single (k i) (Real.exp (3 * heights x i) • X i)) := by
    rw [column_scale hp,Real.exp_neg,heights,Real.exp_log (pow_pos (radius_pos (hx i)) 2)]
  rw [carried]
  simp only [he]
  rw [magnetic p w V f φ (inverted x) k (fun i => Real.exp (3 * heights x i) • X i),
    Finset.prod_smul,smul_mul_assoc,smul_smul,← Real.exp_sum,← Finset.mul_sum,
    ← Real.exp_add,neg_add_cancel,Real.exp_zero,one_smul,reciprocalMoment,map_mul,map_prod]
  rfl

theorem reciprocal_many (h : Laws p w V f t φ)
    (k : Fin (q+2) → Fin 2) (x : Cloud (q+2)) (hx : Function.Injective x)
    (b : Point 2) (h₀ : ∀ i, x i ≠ 0) (hb : ∀ i, x i + b ≠ 0) :
    Φ (reciprocalMoment a M V f t k (translated x b)) =
      Φ (reciprocalMoment a M V f t k x) := by
  have ht := Moving.shift (K := mixed a M Y φ (q+2)) (D := generator w t φ)
    (fun y hy => ⟨joint_at a M Y φ hp.available (region_separated (q := q+2) ▸
      ((region_injective _).mpr hy)),h q _ ((region_injective _).mpr hy)⟩)
    x hx b h₀ hb (fun i => spin r n (Pi.single (k i) 1))
  rw [carried_column hp p w φ k (translated x b) hb,carried_column hp p w φ k x h₀] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Axis.Mixed
end
