module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Continuity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Zoom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Vanishing

/-! A translated difference of cubic columns loses its leading term after normalization. Continuity is needed only at the center of each fixed exterior word. -/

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

open Network.Flow.Slot (scale)
open Insertion (density)
open QFTInfra.Foundation (Point)
variable {p w U u} {P : Probes n F q} {R₀ : Family → Jet ℂ n}
    {V : Values n (Mass F q)} (hV : Recognizes p w U u ψ P V)
    (hp : Full.Chart η P R₀) (hr : Initial.Place.Invariant F R₀)
    (hu : Response.Moves a (M+1) w ψ u)
    (hl : Axis.Mixed.Laws p w U.spectrum U.seed U.ratio (Response.lower a (M+1) ψ))
    {γ : ℝ} (room : Room F q η γ) (h₀ : 0 ≤ q)
    {O : Family} (ho : Network.Flow.Mark.Exterior O) (hO : Remote F O)
    (j : ℕ) {x : Point 2} (hx : ‖x‖ + (scale F j).val*q ≤ q)


theorem scale_cancel (F : Network.Flow.Frame κ) (j l : ℕ) :
    (F.ratio.val^3)^l * (scale F (j+l)).val^3 = (scale F j).val^3 := by
  rw [scale_add,mul_pow,← mul_assoc,Network.Flow.Slot.scale_val F l,
    ← pow_mul,Nat.mul_comm,pow_mul,inv_pow,mul_inv_cancel₀ (pow_ne_zero 3 (pow_ne_zero l F.ratio.property.ne')),
    one_mul]

include hV hp hr hu hl ho hO

theorem moved_read (l : ℕ) :
    pair (P O) (shrinkJet room l (mobile room j hx V)) =
      (scale F (j+l)).val^3 • density p w U ψ u O ((scale F l).val • x) := by
  have h₁ : 0 ≤ q := (by norm_num : (0:ℝ) ≤ 1/3).trans room.lower
  rw [slide_shrink room j l hx h₁]
  exact location hV hp hr room.fit room.upper hu hl (offsetBox (j+l) (fits_slide j l hx h₁))
    (single_inside room.upper _) ho hO

theorem scaled_difference (L : Module.Dual ℝ (Jet ℂ n)) (l : ℕ) :
    (F.ratio.val^3)^l * L (pair (P O) (shrinkJet room l (difference room j hx h₀ V))) =
      (scale F j).val^3 * (L (density p w U ψ u O 0) -
        L (density p w U ψ u O ((scale F l).val • x))) := by
  have he (X Y : Values n (Mass F q)) : shrinkJet room l (X - Y) =
      shrinkJet room l X - shrinkJet room l Y := funext fun i => map_sub _ _ _
  rw [difference,he,pair_sub,moved_read hV hp hr hu hl room ho hO j (fits_zero j h₀) l,
    moved_read hV hp hr hu hl room ho hO j hx l,smul_zero,← smul_sub,map_smul,map_sub,
    smul_eq_mul,← mul_assoc,scale_cancel]

theorem displacement_limit (ha : Smooth.Available s) (L : Module.Dual ℝ (Jet ℂ n)) :
    Tendsto (fun l => (F.ratio.val^3)^l *
      L (pair (P O) (shrinkJet room l (difference room j hx h₀ V)))) atTop (𝓝 0) := by
  have hh : 1 < F.ratio.val := one_lt_pow₀ F.period_gt F.long_pos
  have he : Tendsto (fun l => (scale F l).val) atTop (𝓝 0) := by
    simp only [Network.Flow.Slot.scale_val,← inv_pow]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (inv_pos.mpr F.ratio.property).le
      (inv_lt_one_of_one_lt₀ hh)
  have hz := he.smul_const x
  rw [zero_smul] at hz
  have hd := (density_limit p w U u (ψ := ψ) ho ha L).comp hz
  have ht := (hd.const_sub (L (density p w U ψ u O 0))).const_mul ((scale F j).val^3)
  rw [sub_self,mul_zero] at ht
  exact ht.congr' (Filter.Eventually.of_forall fun l =>
    (scaled_difference hV hp hr hu hl room h₀ ho hO j hx L l).symm)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
