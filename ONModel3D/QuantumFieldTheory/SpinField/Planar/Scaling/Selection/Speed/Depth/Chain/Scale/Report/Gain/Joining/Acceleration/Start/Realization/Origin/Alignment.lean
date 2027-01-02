module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Origin.Bulk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Pairing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Complete

/-! Transport the two sides of a seam, its opposite domain and the template endpoint sum across the exact repricing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Origin

open Network Network.Flow
open Network.Flow.Room (Ample SoundAt)
open Letter.Period
open Letter.Period.Magnetic.Germ (sample sample_zero)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing realForm)
open Selection.Valuation (reduction reduction_surjective constant_reduction)
open Network.Flow.Joint.Density (Actual Reading atPlace)
open scoped Classical Topology

variable {d M : ℕ} {D : Fin d → MvPowerSeries (Fin d) ℝ}
    (hD : ∀ i, MvPowerSeries.constantCoeff (D i) = 0)
    (φ : QuotientRing (Fin d) D M →ₐ[ℝ] RealJet 0)
local notation "π₁" => AlgHom.comp (Subalgebra.val (realForm 0))
  (Separated.evaluate (Nat.zero_le M) φ)

open Filter MeasureTheory Finset
open Network.Volume (Space)
open Acceleration.Support (Carrier Fiber)
open Transfer (Values)
open Network.Flow.Mark (Book)
open QFTInfra.Foundation (Point)
open Transfer.RealArc (column matrix sampled shrink)
open Start.Contact (raw)
variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F G : Frame κ} {T : Tuning κ} {η : Wide} {W : Values}
    {o : F.Tables} {g : G.Tables} {c : ℝ} {S : F.Solvable ι T d o W}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    (e : Start.Local.Repricing F G c η o g x y)
    {ξ : (Fin d → ℝ) → Table.Map F.Tone} {z : Fin d → Jet ℂ 0}
    {b : Book κ} {L : Mark.Space (Jet ℂ 0) →ₗ[Jet ℂ 0] Jet ℂ 0}
    {P : Module.End (Jet ℂ 0) (κ → Jet ℂ 0)}
    {χ : ℝ → Jet ℂ 0} {I : Flow.Family → Point 2 → Jet ℂ 0}
    (A : Actual S η ξ D M (AlgHom.comp (Subalgebra.val (realForm 0))
      (Separated.evaluate (Nat.zero_le M) φ)) z b L P χ I)
    (v : ℝ → Fin d → ℝ) (hv : ∀ i, top 0 (z i) = v 0 i)
    (hp : G.protect = F.protect)
local notation "R₀" => raw F o η x
local notation "C₀" => column e S v
local notation "D₀" => matrix e S
local notation "T₀" => sampled (shrink S) η x
local notation "H₀" => atPlace η ξ D M (π₁) z S.density

local notation "J₀" => Joint.Density.result D M (π₁) z η ξ
local notation "D₁" => Joint.Density.row (π₁) z (Joint.Density.read o η ξ D M S.motor.drift)
local notation "W₁" => Joint.Density.word D M (π₁) o η ξ

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open Transfer (Pair)
open Transfer.Shell (Root)
open Transfer.RealArc (lift)
open Seam (inner outer half)
open Joint.Density (wing)
variable {K u r : ℝ} {X : Finset Site} {p : Root}
    (h : Ample G T K) (hs : Start.Contact.Setup G T u)
    (hw : Carrier G u r X p.2.2) (hm : IsMark p.2.2 p.2.1)

def align (he : G.ends = F.ends) : Pair G ≃ Pair F where
  toFun q := (lift he q.1,lift he q.2)
  invFun q := (lift he.symm q.1,lift he.symm q.2)
  left_inv q := by simp [lift]
  right_inv q := by simp [lift]

def tips (F : Frame κ) (p : Root) (b : Pair F) (f : Rooted → ℝ) :=
  ∑ i : Seam.Tip.Leg F b, f (Flow.root (outer F b p)
    (Motor.tip F false b.2 i (half F false p)))

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem aligned_geometry (h₁ : G.period = F.period) (h₂ : G.long = F.long) (he : G.ends = F.ends)
    (T : Tuning κ) (p : Root) (q : Pair G) :
    inner G q p = inner F (align he q) p ∧
    outer G q p = outer F (align he q) p ∧
    Seam.Opposite.domain G T q = Seam.Opposite.domain F T (align he q) ∧
    (Motor.word G false q.2).size = (Motor.word F false (align he q).2).size ∧
    ∀ f, tips G p q f = tips F p (align he q) f := by
  cases F
  cases G
  dsimp only at h₁ h₂ he
  subst_vars
  exact ⟨rfl,rfl,rfl,rfl,fun _ => rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Origin
end
