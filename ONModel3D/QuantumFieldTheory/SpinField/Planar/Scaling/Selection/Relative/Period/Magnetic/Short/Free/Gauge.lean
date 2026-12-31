module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Print.Couple
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Remote

/-! The two magnetic pairs recover exactly the charge in the analytic gauge. This fixes both the leading decay and the remote normalizers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Free

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Rigidity.Arc (QuotientRing)
open Module MvPowerSeries Finset Filter
open Selection.Return.Local
open LocalTest (regular blend)
open Band (Spectrum)
open Smooth (Available Label Region Mesh sites separated positions columnLabel output outputKernel kernel batch)
open Product (indices groupedSeries joint)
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

variable {q : ℕ} {T : ℝ}

open Network.Flow (Family Item Plain join leaf)
open Network.Flow.Mark (Space Leg)
open Speed.Depth.Radial.Magnetic.Word


open Network.Flow.Mark (word token view phi)
open Network.Flow.Slot (shrinkBy)
open Spin (Seed label Prepared)
open Critical (Spacing)
open Recovery.Letter.Restart.Symmetry (Signed)

namespace Fields

variable {a} {α : ℝ} (u : Fields a α) {J : Type} [CommRing J] [Algebra ℝ J]
    (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] J)

local notation "χ" => u.charge M
local notation "H" => u.read M φ
local notation "W" => label u.spectrum u.seed


open Network.Flow (Fit Tuning Wide)
open Network.Flow.Mark (Book Trace)
open Network.Flow.Slot (Gauge Placement Room)

variable {κ ι : Type} [Fintype ι] {F : Network.Flow.Frame κ} {η : Wide}
    {N : Tuning κ} {o : F.Tables} {x : (ι → ℝ) → Network.Table.Map F.Tone}
    {t : Trace ι J} {l n : ℕ}

local notation "c₀" => Network.Flow.Slot.factor o η ∘ x

theorem character : Print.Character (φ ∘ χ) := by
  refine ⟨?_,fun x hx y hy => ?_⟩
  · rw [Function.comp_apply,u.charge_one,map_one]
  simp only [Function.comp_apply,u.charge_mul M _ hx _ hy,map_mul]

theorem gauge [Fintype κ] (hs : u.Scales M φ) {c : Book κ} {D : Module.End J (κ → J)}
    (h : Fit F) (hp : F.Paid N F.bound) (hm : ∃ m : ℤ, F.ends.unit.val = F.period^m)
    (hg : Gauge o η Δ) (hx : AnalyticAt ℝ x 0) (hx₀ : x 0 = F.slice o η.width)
    (ρ : J →+* ℝ) (hρ : ∀ f, ρ (t.take f) = f 0)
    (hd : c.Printed H D F (t.diagram o η x)) : t.take c₀ = φ (χ F.ratio.val) := by
  refine Print.take_factor hg hp hx hx₀ ρ hρ (u.character M φ) (fun i => ?_)
  have hv := Print.legal_pair h F.long i
  rw [c.state_eq H D hd hv (Print.tuned_pair hm _ _),c.plain H D h hv
    (Network.Flow.Frame.couple_plain _ _)]
  exact u.couple M φ hs _ _

theorem weights (hs : u.Scales M φ) (hg : Gauge o η Δ) (hx : AnalyticAt ℝ x 0)
    (hx₀ : x 0 = F.slice o η.width) (hf : t.take c₀ = φ (χ F.ratio.val))
    (hl : 0 < l) (hd : F.ratio.val^l = b^n) :
    Leading (Network.Flow.Mark.moment H) F.ratio (F.ratio.val^α)
      (t.take (fun z => (Network.Flow.Slot.factor o η (x z))⁻¹)) ∧
    ∀ k i j, t.take (fun z => Network.Flow.Slot.factor o η (x z)^(2*k)) *
      view H (Room.far F k i) (phi J j) = if i = j then 1 else 0 := by
  have ha : AnalyticAt ℝ c₀ 0 := hg.analytic.comp_of_eq hx hx₀
  have ha₀ : c₀ 0 ≠ 0 := by rw [Function.comp_apply,hx₀]; exact hg.positive.ne'
  constructor
  · have hi := Print.take_inv t ha ha₀
    rw [hf] at hi
    have he := (u.character M φ).unit F.ratio.property
    have hu := he.mul_right_cancel (hi.trans ((u.character M φ).inv F.ratio.property).symm)
    rw [show t.take (fun z => (Network.Flow.Slot.factor o η (x z))⁻¹) = φ (χ F.ratio.val⁻¹) from hu]
    exact u.leading_ratio M φ hs _ hl hd
  intro k i j
  have h₁ := Print.take_power t ha (2*k)
  rw [hf] at h₁
  exact (congrArg (· * view H (Room.far F k i) (phi J j)) h₁).trans (u.probe M φ F k hs i j)

end Fields

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Free
end
