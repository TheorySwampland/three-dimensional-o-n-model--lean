module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Unchanged.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Mark.Payment
import Mathlib.Tactic.Positivity

/-! The same exponent in the original ordinary expense controls the inverse factors of every single-leg variation. The absolute depth floor can depend on the degree and moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Unchanged

open Critical Filter Finset Real TreeJet WordJet PowerSeries Reference
open Network
open Network.Flow.Mark (Book)
open Meet.Mixing (mean)
open Contact (Words marks)
open Magnetic.Word.Geometry (Ready)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Survey (Index thickness shell)
open scoped Classical Topology

variable {A X κ : Type} [Fintype A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b : Book κ} {F : Flow.Frame κ} {m g s j k r : ℕ}
    {K : Channel (width m) A} {mark : Fin 2 → A → ℝ}
    {U : ℤ → Expansion ℕ A X}
    {l : Filter ℕ} {P : ℕ → ℝ} {N : ℕ → ℕ}
    {R : ℕ → F.Tone → ℝ}
    {α ε Z C C₀ C₁ C₂ L c H M B σ : ℝ}
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : ℕ → ℤ → Letters A}
local notation "Y" => fun j => Entry.thin m g j

def Priced (K : Channel (width m) A) (g : ℕ) (mark : Fin 2 → A → ℝ)
    (q : ℕ → ℤ → Letters A) (U : ℤ → Expansion ℕ A X) (l : Filter ℕ)
    (F : Flow.Frame κ) (b : Book κ) (P : ℕ → ℝ) (N : ℕ → ℕ) (α C B : ℝ) :=
  ∀ k : ℕ, ∀ r ≥ 1, ∀ ε > (0:ℝ), ∃ d : ℕ, ∀ᶠ s in l,
    ∀ t, F.size t ≤ P s → ∀ j ∈ Icc (Meet.Weight.start C (F.size t)) (N s), d ≤ j →
    ∀ x, ‖x‖ ≤ 1 → ∀ w, Ready α t j w →
      let T := Survey.panel K (Entry.thin m g j) mark (marks b t j w)
      let p := mean (q s (-(j:ℤ))) T.sites
      T.Positive p ∧ Covered T (Profile.test U s (-(j:ℤ))) p x k r B (exp (ε*j))

def Scores (K : Channel (width m) A) (g : ℕ) (mark : Fin 2 → A → ℝ)
    (q : ℕ → ℤ → Letters A) (l : Filter ℕ) (N : ℕ → ℕ) (B : ℝ) :=
  ∃ d : ℕ, ∀ᶠ s in l, ∀ j ∈ Icc d (N s),
    ∀ w, Contact.Parcel m g 0 j K w →
      let T := Survey.panel K (Entry.thin m g j) mark w
      let p := mean (q s (-(j:ℤ))) T.sites
      ∀ o ∈ T.atoms, ∀ i ∈ T.legs, |T.score p o i| ≤ B

variable [Fintype κ] [DecidableEq κ]

set_option maxHeartbeats 1800000 in
omit [MeasurableSingletonClass A] in
theorem priced (hrec : Whitney.Mark.History K g F b α C)
    (he : ∀ s n S, Profile.base ∘ Profile.test U s n (S := S) = mean (q s n) S)
    (hex : Contact.Expenses K Y mark q U l F b P N α C₀)
    (hend : Contact.Endpoints K Y mark q l F b P N R α C₀ H L σ)
    (hc₀ : C₀ ≤ C) (hs : Scores K g mark q l N B) :
    Priced K g mark q U l F b P N α C (B+1) := by
  obtain ⟨d₀,hs₀⟩ := hs
  intro k r hr ε hε
  obtain ⟨d,_,h₁⟩ := cover (A := A) (X := X) (B := B) k r hr hε
  obtain ⟨M,hM,hm⟩ := hex d _ (div_pos (Leaf.charge_pos hε) (by norm_num : (0:ℝ) < 3))
  obtain ⟨j₀,h₂⟩ := eventually_atTop.mp (h₁ M hM)
  refine ⟨max j₀ d₀,?_⟩
  filter_upwards [hm,hend,hs₀] with s hs ht hz t ht' j hj hj' x hx w hw
  obtain ⟨h₃,h₄⟩ := mem_Icc.mp hj
  have h₅ := mem_Icc.mpr ⟨(Layer.later (F.size_nonneg t) hc₀).trans h₃,h₄⟩
  obtain ⟨v,_,hv⟩ := ht t ht'
  have hp := (hv j h₅ w hw).1
  have hu := hz j (mem_Icc.mpr ⟨(le_max_right ..).trans hj',h₄⟩)
    _ (hrec t j h₃ w hw).parcel
  have hf := hs t ht' j h₅ x hx w hw
  let W := Survey.panel K ((Y) j) mark (marks b t j w)
  have hq : W.Positive (Profile.base ∘ Profile.test U s (-(j:ℤ))) := by rw [he]; exact hp
  have hl : W.legs.card ≤ j := (Survey.panel_card ..).trans_le
    ((Contact.marks_length w).trans_le hw.length)
  exact ⟨hp,h₂ j ((le_max_left ..).trans hj') W _ _ x (Profile.test_graded U s _) hq hp hl (he ..) hu
    (Survey.paid K ((Y) j) mark (marks b t j w) U s _ _ _ x d _ hq hp (he ..) hf)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Unchanged
end
