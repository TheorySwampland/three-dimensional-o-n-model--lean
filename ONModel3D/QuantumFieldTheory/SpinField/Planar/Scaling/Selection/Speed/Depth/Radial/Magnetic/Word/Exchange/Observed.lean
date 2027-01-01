module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Panel

/-! The uniform price of reference pairs and the admissible observation history use one common lower threshold for every requested word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange

open Critical Filter Finset WordJet PowerSeries Reference Real
open Network.Flow.Mark (Book)
open Profile (Panel base)
open Meet (PositiveScale window depth)
open Meet.Mixing (mean)
open Meet.Weight (Room)
open Contact (Realization Words Label Request marks Endpoints)
open Magnetic.Word.Geometry (Ready)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3)
open Equator.Window.Ramp.Budget.Plan.Scale (Growth State)
open Survey (shell thickness)
open scoped Classical Topology

variable {A X κ : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] [Fintype κ] [DecidableEq κ] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b : Book κ} {F : Network.Flow.Frame κ} {m g D B₀ : ℕ}
    {K : Channel (width m) (A × Tag.Bits)}
    {p q : ℕ → ℤ → Letters (A × Tag.Bits)} {U : ℤ → Reference.Expansion ℕ (A × Tag.Bits) X}
    {l : Filter ℕ} {a P : ℕ → ℝ} {N : ℕ → ℕ} {y : ℕ → X}
    {R : ℕ → F.Tone → ℝ} {Z : ℕ → Network.Table.Map F.Tone}
    {β ε ζ C C₁ C₂ C₃ C₄ B L c B' L' c' γ M η H : ℝ}
    {ν : State} {ρ : Group3 →* Equiv.Perm (A × Tag.Bits)}
    {f : Values F a B₀}

local notation "Y" => fun j => shell m g (thickness 4 j)
local notation "mark" => fun i (x : A × Tag.Bits) => ζ * Tag.mark i x
local notation "τ" => Request F ε a B₀ D
local notation "Λ" => comap (Request.time (F := F) (ε := ε) (a := a) (B := B₀) (D := D)) l
local notation "W" => row K Y mark p b y f

def Observed (K : Channel (width m) (A × Tag.Bits)) (g : ℕ) (ζ : ℝ)
    (q : ℕ → ℤ → Letters (A × Tag.Bits)) (l : Filter ℕ)
    (F : Network.Flow.Frame κ) (b : Book κ) (P : ℕ → ℝ) (N : ℕ → ℕ) (ε C γ : ℝ) : Prop :=
  ∀ᶠ s in l, ∀ t, F.size t ≤ P s → ∀ j ∈ Icc (Meet.Weight.start C (F.size t)) (N s),
    ∀ w, Ready ε t j w →
      Expense.Record K g j (marks b t j w) ∧
      ∀ i : Survey.Index (marks b t j w),
        |ζ| ≤ exp (γ*j) * √(Survey.referenceMass (K := K) (g := g)
          (H := thickness 4 j) (fun c (x : A × Tag.Bits) => ζ * Tag.mark c x)
          (marks b t j w) (q s (-(j:ℤ))) i)

omit [Nonempty A] [DecidableEq κ] [Fintype κ] in
theorem observed (hm : F.period = (width m:ℝ)) (hK : Meet.Mixing.Interior K)
    (hτ : b.unit.val ≤ 1) (hε : 0 < ε) (hg : 0 < g) (hεg : 16 ≤ (g:ℝ)*ε)
    (hν : Growth ν η H) (hM : 0 ≤ M) (hs : Contact.Sources ν K g mark ρ q l F b P N ε C₁ M) :
    ∃ C γ : ℝ, 0 ≤ γ ∧ Observed K g ζ q l F b P N ε C γ := by
  obtain ⟨A,_,hr⟩ := Expense.record b hm hK hτ hε.le hg hεg
  have h₀ : ∀ t : F.Tone, ∀ j ≥ Meet.Weight.start (max A C₁) (F.size t),
      ∀ w, Ready ε t j w → Expense.Record K g j (marks b t j w) :=
    fun t j hj => hr t j ((Layer.later (F.size_nonneg t) (le_max_left A C₁)).trans hj)
  obtain ⟨γ,hγ,hd⟩ := Expense.denominator hν hM (abs_nonneg ζ) h₀
    (hs.later (le_max_right A C₁))
  refine ⟨max A C₁,γ,hγ,?_⟩
  filter_upwards [hd] with s h t ht j hj w hw
  exact ⟨h₀ t j (mem_Icc.mp hj).1 w hw,h t ht j hj w hw⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange
end
