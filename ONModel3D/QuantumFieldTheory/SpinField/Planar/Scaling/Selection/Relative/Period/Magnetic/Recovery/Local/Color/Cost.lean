module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Word.Clipping

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Word.Realize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Color.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Turn


/-! Each clipped term and its reference subtraction carry precisely the same sign as the original ordinary word. This allows a color projection of the contact graph after continuation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Color

open Selection.Return.Local Selection.Return.Local.Response
open Letter.Period.Magnetic.Axis Letter.Period.Magnetic.Axis.Mixed

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet)
open Module MvPowerSeries Finset
open LocalTest (regular blend)
open Band.Path (amount amount_mono amount_nonneg pathRate pathRate_nonneg)
open Band (Frame Spectrum)
open Digit.Hole (ShiftedTail radius)
open Filter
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
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)




open UniqueCFT.Rigidity.Arc (RealJet)
open UniqueCFT.Rigidity.Profile (Vector Cutoff separation radialCut radialCut_cutoff)
open UniqueCFT.Rigidity.Ward (WardLaw pairAt logRadius)
open Letter.Packet.Field.Low (Outer)
open Smooth (Available Label Region separated)
open Letter.Period.Magnetic.Short.Spin (Seed label Prepared)
open NonGaussian (betaChi)
attribute [local instance] jetGroup jetSpace jetComplete

variable {a M} {n q : ℕ} {he : Outer v} {z : Selection.Return.Local.Level s he 3} (p : Projection z)
    (w : Letter.Period.Neutral s) {α : ℝ} {V : Spectrum s 3} {f : Seed v}
    {t : MvPowerSeries (Fin r) ℝ} {ν : Collision.State} {S₀ : LatticeFamily} {g : RealTest}


open UniqueCFT.Rigidity
local notation "Y" => labels p w (label V f)

open Letter.Period.Magnetic.Short (Cloud origin region locations tags)
open Letter.Period.Magnetic.Short.Free (Fields)
open Smooth (kernel neutral)
open Letter.Period.Magnetic.Germ (specialize)
open Network.Flow (Family)
open Network.Flow.Mark (Exterior Interior moment)
open scoped Matrix

variable (U : Fields a α) (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1))
    (u : Fin r → Jet ℂ n)
local notation "Φ" => Pair.jetRead a M (lower a M ψ)
local notation "I₃" => Band.EnergyIndex v 3 3
local notation "E₀" => Short.Cubic.embedding M U Φ w
local notation "T₀" => Short.Cubic.transfer M U Φ

open Insertion
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter
open Restart.Symmetry (Signed)
open Network.Flow.Mark.Orbit (polarity permute)
open Letter.Period.Magnetic.Short.Spin (kernel_turn turn_input rotate_signed)
open Smooth (turn)
open Letter.Period.Magnetic.Short (Scaled)
open QFTInfra.Foundation (radius)

open MeasureTheory
open QFTInfra.Foundation (Point)
open Network.Flow (Plain)
open Network.Flow.Mark.Orbit (changeItem)
open Initial.Place (Valid)

set_option maxHeartbeats 900000

theorem signed_at (g : Signed (Fin 2)) {O : Family} (ho : Interior O)
    {y : Vector} (hy : ∀ i, locations O i ≠ y) :
    polarity g O • density p w U ψ u (permute g O) y = density p w U ψ u O y := by
  have hx : Function.Injective (Fin.cons y (locations O) : Cloud (O.1+1)) :=
    Fin.cons_injective_iff.mpr ⟨fun ⟨i,hi⟩ => hy i hi,ho.2⟩
  have hs := signed_source p w U ψ u (U.prepared.lower.trans U.prepared.upper) g (colorAt O) hx
  have hp : polarity g O = ∏ i, g.sign (colorAt O i) :=
    Finset.prod_congr rfl fun i _ => ite_eq_left (ho.1 i)
  have hf : Short.Cubic.factor M U (Short.Free.permute g O) = Short.Cubic.factor M U O := by
    rw [Short.Cubic.factor,Short.Cubic.factor,Short.Free.same_unit]
    rfl
  rw [hp,same_color g ho.1]
  simp only [density,Function.comp_apply,Short.Free.same_position,hf,hs,map_smul]
  rfl

theorem signed_cut (g : Signed (Fin 2)) {O : Family} (ho : Interior O)
    (y : Vector) {t : ℝ} (ht : 0 < t) :
    polarity g O • clipped p w U ψ u (permute g O) t y = clipped p w U ψ u O t y := by
  have he (z : Network.Flow.Item) : (changeItem g z).center = z.center := by cases z <;> rfl
  have hd (z : Network.Flow.Item) : (changeItem g z).first = z.first := by cases z <;> rfl
  have hh : Word.Away (permute g O) t y ↔ Word.Away O t y := by
    unfold Word.Away
    refine forall_congr' fun i => ?_
    change t * (changeItem g (O.2 i)).first <
      QFTInfra.Foundation.radius (y - (changeItem g (O.2 i)).center) ↔ _
    rw [he,hd]; rfl
  have hi (A : Family) :
      clipped p w U ψ u A t y = if Word.Away A t y then density p w U ψ u A y else 0 := by
    unfold clipped hard
    split
    · exact (ite_eq_left (show Word.Away A t y from by assumption)).symm
    exact (ite_eq_right (show ¬ Word.Away A t y from by assumption)).symm
  rw [hi,hi]
  by_cases h : Word.Away O t y
  · rw [ite_eq_left (hh.mpr h),ite_eq_left h]
    exact signed_at p w U ψ u g ho (h.ne ht)
  rw [ite_eq_right (hh.not.mpr h),ite_eq_right h,smul_zero]

variable {κ : Type} {F : Network.Flow.Frame κ} {P : Family → Jet ℂ n}

def SignedCost (F : Network.Flow.Frame κ) (P : Family → Jet ℂ n) (D : Word.Data n) :=
  ∀ (g : Signed (Fin 2)) (O : Family), Valid F O → Plain O →
    ∀ (v : ℝ) (t : ℝ), 0 < t →
      polarity g O • D.cost P (permute g O) 1 (cube v) t = D.cost P O 1 (cube v) t

theorem cost (ψ : QuotientRing (Fin r) a.drift (M+1) →ₐ[ℝ] RealJet (n+1))
    (hf : Network.Flow.Fit F) (hp : Full.Signs F P) :
    SignedCost F P (Word.actual p w U ψ u) := by
  intro g O hv ho v t ht
  rw [Word.Data.cost,Word.Data.cost,smul_sub,← integral_smul]
  refine congrArg₂ (· - ·) (integral_congr_ae (.of_forall fun y =>
    signed_cut p w U ψ u g (Network.Flow.Mark.plain_interior hf hv.1 ho) y ht)) ?_
  change polarity g O • (P (permute g O) * _) = P O * _
  rw [← smul_mul_assoc,hp g O hv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Color
end
