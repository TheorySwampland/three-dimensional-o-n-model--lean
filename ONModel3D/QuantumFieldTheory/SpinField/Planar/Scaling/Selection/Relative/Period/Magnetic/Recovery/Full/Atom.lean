module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Align
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Normal.Extend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Sample

/-! Test a projected substitution on constant atoms along the prescribed real arc. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full.Physical

open Network Network.Flow
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open Slot (Mass point Room scale)
open Initial (Tested)
open Initial.Window (shrink reduced shrink_point shrink_tested)
open Magnetic.Germ (sample specialize formal)
open Finset MvPowerSeries
open scoped Classical Topology

variable {κ ι : Type} [Fintype ι] [DecidableEq ι]
    {F : Network.Flow.Frame κ} {u γ Δ : ℝ} {n M k : ℕ} {η : Wide}
    {Z : ι → MvPowerSeries ι ℝ} {o : F.Tables}
    {x : (ι → ℝ) → Table.Map F.Tone}

local notation "W" => Mass F u
local notation "E" => (Fin 2 → W)
local notation "B" => (ι → ℝ)

def basic (j : Fin 2) (w : Slot.Local F u) (i : Fin 2) : Mark.Atom ι F u where
  n := 1
  label _ := w
  weight _ _ := if i = j then 1 else 0
  analytic _ := analyticAt_const

omit [DecidableEq ι] in
theorem input (η : Wide) (j : Fin 2) (w : Slot.Local F u) (z : B) :
    (fun i => (basic j w i).input η z) = Pi.single j (point η w) := by
  funext i
  by_cases hi : i = j
  · subst i
    rw [Pi.single_eq_same,Mark.Atom.input]
    change (∑ _ : Fin 1, (if j = j then (1:ℝ) else 0) • point η w) = _
    rw [Fin.sum_univ_one,ite_eq_left rfl,one_smul]
  simp [basic,Mark.Atom.input,hi]

variable (h : Room F u η γ)

omit [DecidableEq ι] in
theorem atomic (a : Mark.Atom ι F u) (O : Family) (d : ℕ) (z : B) :
    Mark.observe h o x O z (shrink h d (a.input η z)) = a.shrunken o η x O d z := by
  simp only [Mark.observe,Mark.Atom.input,map_sum,map_smul,smul_eq_mul,shrink_point,Slot.pairing_point]
  rfl

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    (p : Slot.Placement F u) (hn : n ≤ M)
    (ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n)
    {O : Family} {c : Fin 2} {d : ℕ}

def Samples (o : F.Tables) (x : B → Table.Map F.Tone) (Z : ι → MvPowerSeries ι ℝ)
    (M k : ℕ) (O : Family) (c : Fin 2) (d : ℕ) : Prop :=
  ∀ I : Fin 2 → Mark.Atom ι F u,
    sample Z M ((Mark.Atom.orbit I c).shrunken o η x O d) =
      sample Z M (fun z => Mark.observe h o x O z
        (h.replacement p o k d c (x z) (Mark.Orbit.project (fun i => (I i).input η z))))

include hn in
theorem Samples.on_point (hs : Samples h p o x Z M k O c d)
    (j : Fin 2) (w : Slot.Local F u) :
    let I : E := Pi.single j (point η w)
    specialize ψ (formal (fun z => Mark.observe h o x O z (shrink h d (Mark.Orbit.project I c)))) =
      specialize ψ (formal (fun z => Mark.observe h o x O z
        (h.replacement p o k d c (x z) (Mark.Orbit.project I)))) := by
  let I := basic (ι := ι) j w
  have he := hs I
  have hl : (Mark.Atom.orbit I c).shrunken o η x O d =
      fun z => Mark.observe h o x O z (shrink h d (Mark.Orbit.project (Pi.single j (point η w)) c)) := by
    funext z
    rw [← atomic h,← input η j w z,Mark.Orbit.project_input]
  rw [hl] at he
  simp only [I,input] at he
  exact congrArg (Separated.along hn ψ) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full.Physical
end
