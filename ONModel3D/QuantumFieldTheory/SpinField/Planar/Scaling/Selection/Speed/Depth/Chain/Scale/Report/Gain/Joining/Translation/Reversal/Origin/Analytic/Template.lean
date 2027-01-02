module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Analytic.Catalog
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Analytic.Front
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Reflection.Identity

/-! Obtain one reflected catalogue from a single reference station. The catalogue applies to every order of the same stationary curve with its measured insertion row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Estimate

open Critical Network Network.Flow
open Letter.Packet.Field.Low (Setup Outer)
open Letter.Period (StationaryCoordinates Neutral)
open Selection.Letter.Period
open Selection.Letter.Period.Magnetic
open Selection.Letter.Period.Magnetic.Insertion
open Selection.Letter.Period.Magnetic.Insertion.Physical (Station)
open Letter.Period.Magnetic.Axis.Mixed (Laws)
open Short.Free (Fields)
open Selection.Return.Local (Projection)
open Selection.Return.Local.Response (Moves lower)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing realForm)
open QFTInfra.Foundation (Point)
open Acceleration.Support (Fiber)
open Acceleration.Start.Transfer (amount)
open scoped Matrix Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Letter.Packet.Field.Model Q Δ m A} {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {he : Outer v} {z : Selection.Return.Local.Level s he 3} {p : Projection z} {w : Neutral s}
    {α : ℝ} {U : Fields a α} {n M : ℕ} {hn : n ≤ M}
    {φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n}
    {ψ : QuotientRing (Fin r) a.drift (M+1) →ₐ[ℝ] RealJet (n+1)}
    {κ τ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ]
    {F : Network.Flow.Frame κ} {o : F.Tables} {N : Tuning κ} {V : Flow.Family → ℝ}
    {η : Wide} {h : Slot.Room F (1/3) η (F.ratio.val^3)}
    {S : F.Solvable τ N r o V} {ξ : (Fin r → ℝ) → Table.Map F.Tone}
    {W : Matrix (Fin r) (Fin r) (Separated.Quotient a.drift M)}
    (b : Station p w U hn φ ψ h S ξ W)
    {γ : ℝ → Fin r → ℝ} (hγ : AnalyticAt ℝ γ 0) (h₀ : γ 0 = 0)
    (hψ : Acceleration.Start.Realization.Probe.Sampled γ ψ)
    {O : Flow.Family} {x y : Point 2} {σ : Spacing}

open Network.Flow.Mark (Book)
open Network.Flow.Room (Proper)
open Selection.Letter.Period.Magnetic.Short.Free.Fields (pairAt)
open Acceleration.Start.Realization
open Acceleration.Start.Realization.Response (Matches)
open Acceleration.Start.Contact (raw)
local notation "π₁" => AlgHom.comp (Subalgebra.val (realForm n)) (Separated.evaluate hn φ)
local notation "Φ" => Selection.Return.Local.Pair.jetRead a (M+1) (Selection.Return.Local.Response.lower a (M+1) ψ)
local notation "χ" => (Φ) ∘ U.charge (M+1)
local notation "F₁" => U.read (M+1) Φ
local notation "K₁" => density p w U ψ (velocity a ψ)
local notation "D₁" => b.sheet.dual
local notation "R₁" => Flow.Joint.Density.word a.drift M (π₁) o η ξ
local notation "r₀" => raw F o η (ξ ∘ γ)

set_option maxHeartbeats 3100000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1024

open Network.Flow.Joint.Density (atPlace)
open Short (locations)
local notation "T₁" => RingHom.mapMatrix (Separated.along hn φ) W *ᵥ velocity a ψ
local notation "P₁" => atPlace η ξ a.drift M (π₁) (T₁) S.density
local notation "v₀" => Joining.Translation.Interior.Reflection.imageWord O x σ

variable (hl : Laws p w U.spectrum U.seed U.ratio (Selection.Return.Local.Response.lower a (M+1) ψ))
    (ht : Joining.Translation.Interior.Reflection.Units F O x σ)

variable (ho : Proper F O) (hp : Plain O) (hu : U.seed.Cubic)

open Joining.Translation.Interior.Reflection (sampled_lower curve identity)
local notation "U₁" => Insertion.Chain.pulse K₁
variable {B C R L A₀ c : ℝ} {G : Network.Flow.Frame κ}
    {g : Flow.Family → Flow.Sphere → ℝ → ℝ}

open Joining.Translation.Interior.Reflection (denominator_ne separation)
open Network.Flow.Mark (datum datum_analytic)

include b in
theorem catalog_of_station {V₀ X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {δ : V₀ → X} (hd : ∀ i, ‖δ i‖ ≤ 1)
    {Γ : X → Fin r → ℝ} (hΓ : AnalyticAt ℝ Γ 0) (hz : Γ 0 = 0)
    {g₁ : V₀ → Flow.Family → Flow.Sphere → ℝ → ℝ}
    (hC : 1 ≤ C) (hB : 0 ≤ B) (hc : 0 < c)
    (hP : ∀ i, InsertionBound F G η c C B (g₁ i)) :
    ∃ R L A₀ : ℝ, 1 ≤ R ∧ 1 ≤ L ∧ 0 ≤ A₀ ∧
      ∀ i, Catalog η ξ (along Γ δ i) S h.fit (g₁ i) R L A₀ := by
  refine catalog S h.fit b.sheet.placement hC hB hc hP ?_
  intro i j k x s h'
  let v := F.lowWord k
  let E := datum o η ξ (Network.Flow.Frame.couple s s)
  let P := fun l : Fin v.1 => datum o η ξ (pairAt (separation h' h.fit.pos l) (depth v l) s)
  let M := fun z => (∏ l, P l z / E z) * Joint.Density.scalar o η ξ S.twin (i,j) z
  have he : AnalyticAt ℝ E 0 := datum_analytic o η b.sheet.analytic _
  have hp (l) : AnalyticAt ℝ (P l) 0 := datum_analytic o η b.sheet.analytic _
  have ha : AnalyticAt ℝ M 0 := (Finset.analyticAt_fun_prod _ fun l _ =>
      (hp l).div he (denominator_ne b h')).mul
    (Joint.Density.analytic o η b.sheet.analytic b.base S.twin (i,j))
  exact along_budget hd hΓ hz ha

include b hγ h₀ hψ hl hu in
theorem apply_catalog (hcat : Catalog η ξ γ S h.fit g R L A₀)
    (hplace : ∀ v q, Probe.jet n (g v q) = P₁ (v,q)) :
    TemplateBound F (U₁) (D₁) R (L^n * A₀) := by
  intro i j k y hy l
  obtain ⟨x,s,h',hh⟩ := hcat i j k
  obtain ⟨hy₁,hy₂,hy₃,h₄⟩ := hh y hy
  rw [Joining.Translation.Interior.Reflection.identity b hγ h₀ hψ hl h'
    (low_proper h.fit b.sheet.placement k) (F.lowWord_plain k) hu i j hy₁ hy₂ hy₃,← hplace]
  exact h₄ n l

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Estimate
end
