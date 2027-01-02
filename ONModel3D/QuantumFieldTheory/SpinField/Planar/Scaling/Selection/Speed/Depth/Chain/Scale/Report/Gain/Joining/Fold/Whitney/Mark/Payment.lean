module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Mark.Sharp
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Mark.Upper
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf.Interior
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Pass the sharper clipping estimate through the ordinary expense certificate. The lower bound depending on degree is an absolute depth, never a multiple of the diagram size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Mark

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
    {b : Book κ} {F : Flow.Frame κ} {m g s j k : ℕ}
    {K : Channel (width m) A} {mark : Fin 2 → A → ℝ}
    {U : ℤ → Expansion ℕ A X}
    {l : Filter ℕ} {P : ℕ → ℝ} {N : ℕ → ℕ}
    {R : ℕ → F.Tone → ℝ}
    {α ε Z C C₀ C₁ C₂ L c H M B σ : ℝ}
    {p : Read.Budget k}
local notation "Y" => fun j => Entry.thin m g j
local notation "T" => fun j => Survey.panel K ((Y) j) mark
local notation "V" => Profile.sample T U
local notation "D" => Profile.test U s (-(j:ℤ))

open Equator.Window.Ramp.Budget.Plan.Scale (Growth State)
open Recovery.Letter.Restart.Symmetry (Group3)

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : ℕ → ℤ → Letters A} {ν : State} {β : Group3 →* Equiv.Perm A} {a₀ a₁ μ : ℝ}

variable [Fintype κ] [DecidableEq κ]

def Trim (K : Channel (width m) A) (g j : ℕ) (mark : Fin 2 → A → ℝ)
    (w : List Signal.Mark) (U : ℤ → Expansion ℕ A X) (s : ℕ)
    (x : X) (k : ℕ) (r H B c : ℝ) : Prop :=
  let W := Survey.panel K (Entry.thin m g j) mark w
  Leaf.Directional W (Profile.test U s (-(j:ℤ))) x k r H (1/2) c B j ∧
  testNorm k r (Leaf.reduced W (Profile.test U s (-(j:ℤ))) x k r H (1/2) - W.series (Profile.test U s (-(j:ℤ))) x) ≤
    exp (-(c/2)*j)*(2*B)^(w.length+1)

omit [MeasurableSingletonClass A] in
set_option maxHeartbeats 1600000 in
theorem payment (he : ∀ s n S, Profile.base ∘ Profile.test U s n (S := S) = mean (q s n) S)
    (hex : Contact.Expenses K Y mark q U l F b P N ε C₀)
    (hend : Contact.Endpoints K Y mark q l F b P N R ε C₀ B L σ)
    (ho : Contact.Overflow K Y mark q l F b P N ε C₁ H c)
    (hc₀ : C₀ ≤ C) (hc₁ : C₁ ≤ C) (hB : 1 ≤ B) (hc : 0 < c) (ha : 0 < α) (k : ℕ) :
    ∃ d : ℕ, ∀ᶠ s in l, ∀ t, F.size t ≤ P s →
      ∀ j ∈ Icc (Meet.Weight.start C (F.size t)) (N s), d ≤ j →
      ∀ x, ‖x‖ ≤ 1 → ∀ w, Ready ε t j w →
        Trim K g j mark (marks b t j w) U s x k (Arm.test α k j) H (2*B) (Leaf.charge c) := by
  obtain ⟨d,_,h₁⟩ := sharp (A := A) (X := X) k H hc
    (show 1 ≤ 2*B by linarith only [hB]) ha (by norm_num : (0:ℝ) < 1/2)
  obtain ⟨M,hM,hm⟩ := hex d _ (div_pos (Leaf.charge_pos hc) (by norm_num : (0:ℝ) < 3))
  obtain ⟨j₀,h₂⟩ := eventually_atTop.mp (h₁ M hM)
  refine ⟨j₀,?_⟩
  filter_upwards [hm,hend,ho] with s hs ht hz t ht' j hj hj' x hx w hw
  obtain ⟨h₃,h₄⟩ := mem_Icc.mp hj
  have sub {d : ℝ} (h : d ≤ C) : j ∈ Icc (Meet.Weight.start d (F.size t)) (N s) :=
    mem_Icc.mpr ⟨(Layer.later (F.size_nonneg t) h).trans h₃,h₄⟩
  obtain ⟨v,_,hr⟩ := ht t ht'
  obtain ⟨hp,hr'⟩ := hr j (sub hc₀) w hw
  have hu := hz t ht' j (sub hc₁) w hw
  have hf := hs t ht' j (sub hc₀) x hx w hw
  let W := Survey.panel K ((Y) j) mark (marks b t j w)
  have hq : W.Positive (Profile.base ∘ Profile.test U s (-(j:ℤ))) := by rw [he]; exact hp
  have hl : W.legs.card ≤ j := (Survey.panel_card ..).trans_le
    ((Contact.marks_length w).trans_le hw.length)
  have hy := h₂ j hj' W _ x _ (Profile.test_graded U s _) hq hp hl (he ..) hr'.subword hu
    (Survey.paid K ((Y) j) mark (marks b t j w) U s _ _ _ x d _ hq hp (he ..) hf)
  rw [show W.legs.card = (marks b t j w).length from Survey.panel_card ..] at hy
  exact hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Mark
end
