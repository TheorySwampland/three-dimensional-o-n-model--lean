module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust.Premise
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust.Assemble
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use the same frame-independent bounds for every depth, sensor and admissible separation. -/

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

variable [Nonempty A] [DecidableEq κ]
set_option maxHeartbeats 3000000 in
theorem result (u : Lookup.Rule hν hS h hψ freq δ τ g m z t D)
    (hc : Cap hν K G ψ e freq τ C₀ D₀ c₀ c)
    (hr : Geometry F b m G b₀ B R₀ ρ α)
    (hw : Meet.PositiveScale l w) (hN : Common l w N) (hl : l ≤ atTop)
    (hP : ∀ᶠ n in l, P n) (hη : ε ≤ η) (hζ : 0 < ζ)
    (hap : ∀ᶠ j : ℕ in atTop, Thick.Aperture ν η k₀ n₀ j) (hk : k₀ ≤ b₀)
    (hb : ∀ s n, Baseline Z s n) (hs : ∀ s n, Consistent Z s n)
    (he : ∀ s n S, Profile.base ∘ Profile.test Z s n (S := S) = mean (V₀ s n) S)
    (hprod : Production l U₀ K Z)
    {C₁ C₂ L₁ b₁ b₂ : ℝ} {M : ℕ → F.Tone → ℝ}
    (hex : Contact.Expenses K Y mark V₀ Z l F b J₀ U₀ α C₁)
    (hend : Contact.Endpoints K Y mark V₀ l F b J₀ U₀ M α C₂ b₁ L₁ b₂)
    (h₁ : 1 ≤ b₁) :
    ∃ C ≥ (1:ℝ), ∀ k : ℕ, ∃ V ≥ (1:ℝ), ∀ c' ∈ Set.Ioc (0:ℝ) c,
    ∀ β > (0:ℝ), ∀ γ ∈ Set.Ioc (0:ℝ) (1/2), ∃ J : ℕ,
    ∀ᶠ s in l, ∀ y : F.Tone, F.size y ≤ J₀ s →
      ∀ j ∈ Icc (Meet.Weight.start C (F.size y)) (U₀ s), J ≤ j →
      ∃ L', ∃ P' : Sensor (A × Tag.Bits) 0 L', Thick.Weak H P' j ε ∧
      ∀ x : X, ‖x‖ ≤ 1 →
        let W := box (Survey.extentBox m j)
        let Q' := table (hb s (-(j:ℤ))) W x
        let r' := Arm.test β k j
        let η' := exp (-c'*j)
        Transferable K (Layout.budget m b₀) j k r' γ η' Q' ∧
        StableLaw K (Layout.budget m b₀) j k r' γ η' Q' ∧
        Certificate hν K P' G b₀ j b y R₀ ρ (time₀ (s+a)) B
          (hb s (-(j:ℤ))) x k r' γ ζ α C₀ D₀ η' V := by

  obtain ⟨C,hC,h₀,h₂⟩ := premises L u hc hr hw hN hl hP hη hζ hap hk hb hs he
  let C' := max (max 1 C₁) (max C₂ C)
  have h₃ : 1 ≤ C' := (le_max_left ..).trans (le_max_left ..)
  have h₄ : C ≤ C' := (le_max_right ..).trans (le_max_right ..)
  refine ⟨C',h₃,fun k => ⟨cost k (2*b₁) D₀,?_,?_⟩⟩
  · have hD := hc.one.trans hc.height
    have h₅ := Nat.cast_nonneg (α := ℝ) k
    unfold cost
    nlinarith
  intro c' hc' β hβ γ hγ
  obtain ⟨J₁,h₅⟩ := window hprod b₀ k hβ hγ.1 hγ.2 c'
  obtain ⟨J₂,h₆⟩ := hex.uniform hend h₀ h₁ hc.positive he k hβ hγ.1
  obtain ⟨J₃,h₇⟩ := eventually_atTop.mp (save (hc'.2.trans_lt hc.small) (2*b₁))
  refine ⟨max J₁ (max J₂ J₃),?_⟩
  filter_upwards [h₂,h₅,h₆] with s hv hq hf y hy j hj hj'
  obtain ⟨hlo,hhi⟩ := mem_Icc.mp hj
  obtain ⟨L',P',hP',hS'⟩ := hv y hy j (mem_Icc.mpr
    ⟨(Layer.later (F.size_nonneg y) h₄).trans hlo,hhi⟩)
  refine ⟨L',P',hP',?_⟩
  intro x hx
  obtain ⟨hT,hF⟩ := hq j (mem_Icc.mpr ⟨by omega,hhi⟩) (hb ..) x hx
  refine ⟨hT,hF,?_⟩
  have ht : exp (-c*j) ≤ exp (-c'*j) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hc'.2) (Nat.cast_nonneg _))
  have hv' := (hS' x).mono ht
  have hη' : exp (-(Leaf.charge c₀)*j) * (2*b₁) ≤ exp (-c'*j) := by
    rw [mul_comm]
    exact h₇ j (by omega)
  refine hv'.assemble (b := 2*b₁) ?_ hc.one hc.height hγ.1.le hγ.2
    (by linarith only [h₁]) hη' le_rfl hT hF
  intro v hv'' hi
  exact Leaf.observe K (Y j) mark x (marks b y j v) (hb s (-(j:ℤ))) hi (hs s (-(j:ℤ))) (he s (-(j:ℤ)) _)
    (hf y hy j hj (by omega) x hx v hv'')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust
end
