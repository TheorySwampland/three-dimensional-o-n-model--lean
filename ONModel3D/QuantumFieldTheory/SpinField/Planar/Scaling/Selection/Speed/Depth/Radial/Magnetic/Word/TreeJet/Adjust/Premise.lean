module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust.Witness
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust.Supply
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust.Cap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust.Probability
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust.Fit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose the actual physical station and the geometry uniformly over the whole usable depth interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust

open Filter Finset Real WordJet PowerSeries
open scoped Classical Topology



open Critical Filter MeasureTheory NonGaussian Stress Chain
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band (Tree domain)
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Recovery.Layer.Band.Tree (combine extent iterate)
open Meet.Restart
open Chain.Scale.Report.Gain.Carrier (reader)
open Chain.Scale.Report.Gain.Carrier.Spin.Table (drawn)
open UniqueCFT.Report (Law)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {A J : Type} [Fintype A] [Fintype J] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q r m : ℕ} {ψ : RealTest} {f : Piece.Row q r → RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A} {e : Tag.Gain}
    {ε d δ τ freq z t : ℝ} {g : J → RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}
    {D : (Tag.Slot (Piece.Row q r) J → ℝ) → Law (A × Tag.Bits)}
    {l : Filter ℕ} {w N : ℕ → ℝ} (L : ℕ)

local notation "P" => Chain.accepted ν g m z t L
local notation "Q" => Lookup.masked hν hS h hψ P freq g m z D L
local notation "K" => Lookup.channel ψ f g m z D
local notation "H" => Lookup.interior ψ f g m z D
local notation "U" => Lookup.letters hν S h ψ freq g m z t D L
local notation "Tip" => Meet.Terminal.rule («K» := K) H

open Meet.Weight (threshold actual start)
variable {κ : Type} {F : Network.Flow.Frame κ} {b : Network.Flow.Mark.Book κ}
    {a G B : ℕ} {ζ η α : ℝ} {R₀ : Spacing}
open Magnetic.Word.Contact (Words marks Realization Restoring)
open Magnetic.Word.Geometry (scene Ready)
open Survey (panel shell thickness)
open Meet.Mixing (mean)

local notation "time₀" => time (log (width L)) (log (width m))
local notation "Y" => fun j => shell m G (thickness 4 j)
local notation "mark" => fun i (x : A × Tag.Bits) => ζ * Tag.mark i x

variable [Fintype κ] {ρ : Spacing} {b₀ k₀ n₀ : ℕ} {C₀ D₀ c₀ c : ℝ}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Z : ℤ → Reference.Expansion ℕ (A × Tag.Bits) X}
local notation "V₀" => fun n i => U (Depth.move i (n+a))
local notation "U₀" => actual w N
local notation "J₀" => Meet.Weight.threshold w N

set_option maxHeartbeats 2500000 in
theorem premises (u : Lookup.Rule hν hS h hψ freq δ τ g m z t D)
    (hc : Cap hν K G ψ e freq τ C₀ D₀ c₀ c)
    (hr : Geometry F b m G b₀ B R₀ ρ α)
    (hw : Meet.PositiveScale l w) (hN : Common l w N) (hl : l ≤ atTop)
    (hP : ∀ᶠ n in l, P n) (hη : ε ≤ η) (hζ : 0 < ζ)
    (hap : ∀ᶠ j : ℕ in atTop, Thick.Aperture ν η k₀ n₀ j) (hk : k₀ ≤ b₀)
    (hb : ∀ s n, Baseline Z s n) (hs : ∀ s n, Consistent Z s n)
    (he : ∀ s n S, Profile.base ∘ Profile.test Z s n (S := S) = mean (V₀ s n) S) :
    ∃ C ≥ (1:ℝ), Contact.Overflow K Y mark V₀ l F b J₀ U₀ α C C₀ c₀ ∧
    ∀ᶠ s in l, ∀ y : F.Tone, F.size y ≤ J₀ s →
      ∀ j ∈ Icc (Meet.Weight.start C (F.size y)) (U₀ s),
      ∃ L₁, ∃ V : Sensor (A × Tag.Bits) 0 L₁, Thick.Weak H V j ε ∧
      ∀ x : X, Witness hν K V G b₀ j b y R₀ ρ (time₀ (s+a)) B
        (hb s (-(j:ℤ))) x ζ α D₀ (exp (-c*j)) := by
  obtain ⟨d₀,hd⟩ := hc.paid
  have hwidth := F.period_gt.trans_eq hr.width_eq
  have hgeo := Target.accurate (ε := α) hw hN hl (log_pos hwidth)
    (log (width L)) a hr.protect hr.large hr.ratio
    (show R₀.val ≤ 1 by linarith only [hr.small])
    (show 2 ≤ R₀.val*F.protect by linarith only [hr.room])
    (show b.hi < R₀.val by exact hr.inner.trans_lt (div_lt_self R₀.property (by norm_num)))
  have hfit := hr.fits hw hN hl (log_pos hwidth) (log (width L)) a
  obtain ⟨C,hC,hj⟩ := hr.depth H
  obtain ⟨C',hC',hstep⟩ := Contact.enlarge (F := F) ((hd.and hap).and (eventually_ge_atTop (a+1))) hC
  have hvisit := supply L u hr.width_eq hw hN hl hP hη d₀ a
  refine ⟨C',hC.trans hC',?_,?_⟩
  · filter_upwards [hvisit] with s hvisit' y _ j hℓ v hv
    obtain ⟨ho,hi⟩ := mem_Icc.mp hℓ
    obtain ⟨⟨hp,_⟩,ha⟩ := hstep y j ho
    obtain ⟨L₁,Vh,V,heq,hv',_⟩ := hvisit' j (mem_Icc.mpr ⟨by omega,hi⟩)
    have hy := (hj y j ((Layer.later (F.size_nonneg y) hC').trans ho)).2.1 v hv
    rw [← heq]
    exact (hp V Vh hv').1 hy ζ hζ
  filter_upwards [hvisit,hgeo,hfit] with s hvisit' hacc hfits y hy j hℓ
  obtain ⟨ho,hi⟩ := mem_Icc.mp hℓ
  obtain ⟨⟨hp,ht⟩,ha⟩ := hstep y j ho
  obtain ⟨L₁,Vh,V,heq,hv',hm,hε,hw'⟩ := hvisit' j (mem_Icc.mpr ⟨by omega,hi⟩)
  obtain ⟨hcx,hp',hs'⟩ := hj y j ((Layer.later (F.size_nonneg y) hC').trans ho)
  have h₀ : ∀ W, Profile.base ∘ Profile.test Z s (-(j:ℤ)) (S := W) = mean ((reader V).draw ν) W := by
    intro W
    rw [heq]
    exact he _ _ _
  exact ⟨L₁,V,hε,fun x => ⟨hcx,hs s (-(j:ℤ)),h₀,probability (hb ..) x h₀ _,hm,
    hr.ratio,hfits y hy,hv'.2.1,⟨η,k₀,n₀,ht,hk,hw'⟩,(hp V Vh hv').2,hr.gap,hζ,hp',hs',
    hacc y hy j (by omega) hi⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust
end
