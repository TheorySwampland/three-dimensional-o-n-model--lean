module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Survey

/-! Use a common order-independent charge per letter for all
finite truncation norms in the moving window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact

open Network Network.Diagram
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready scene)
open Filter Finset WordJet PowerSeries Real Reference
open Meet.Mixing (mean)
open Survey (allowance)
open Profile (base)
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Flow.Frame κ}
    {b : Book κ} {t : F.Tone}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : Type} [Fintype A] [MeasurableSpace A]
    {l : Filter ℕ} {P : ℕ → ℝ} {N : ℕ → ℕ}
    {a j k s : ℕ} {B L ε c C : ℝ}
    {R : ℕ → F.Tone → ℝ}
    {K : Channel a A} {Y : ℕ → Signal.Mark → ℕ × Finset Site}
    {m : Fin 2 → A → ℝ} {q : ℕ → ℤ → Letters A}
    {U : ℤ → Expansion ℕ A X}
    {r : Realization b t}

local notation "T" => fun j => Survey.panel K (Y j) m
local notation "G" => Profile.sample T U
local notation "Q" => q s (-(j:ℤ))


def Expenses (K : Channel a A) (Y : ℕ → Signal.Mark → ℕ × Finset Site)
    (m : Fin 2 → A → ℝ) (q : ℕ → ℤ → Letters A) (U : ℤ → Expansion ℕ A X)
    (l : Filter ℕ) (F : Flow.Frame κ) (b : Book κ) (P : ℕ → ℝ)
    (N : ℕ → ℕ) (ε C : ℝ) :=
  ∀ i, ∀ η > (0:ℝ), ∃ D ≥ (1:ℝ), ∀ᶠ s in l, ∀ t, F.size t ≤ P s →
    ∀ j ∈ Icc (Meet.Weight.start C (F.size t)) (N s),
    ∀ x, ‖x‖ ≤ 1 → ∀ w, Ready ε t j w →
      Survey.Paid K (Y j) m (marks b t j w) U s (-(j:ℤ)) (q s (-(j:ℤ))) x
        i (Profile.degree i*(4*i)) (D * exp (η*j))

def Endpoints (K : Channel a A) (Y : ℕ → Signal.Mark → ℕ × Finset Site)
    (m : Fin 2 → A → ℝ) (q : ℕ → ℤ → Letters A)
    (l : Filter ℕ) (F : Flow.Frame κ) (b : Book κ) (P : ℕ → ℝ)
    (N : ℕ → ℕ) (R : ℕ → F.Tone → ℝ) (ε C B L c : ℝ) :=
  ∀ᶠ s in l, ∀ t, F.size t ≤ P s →
    ∃ r : Realization b t, r.value = R s t ∧
      ∀ j ∈ Icc (Meet.Weight.start C (F.size t)) (N s), Restoring K Y m q b t s j r ε B L c

theorem Expenses.control (h : Expenses K Y m q U l F b P N ε C)
    (hv : Endpoints K Y m q l F b P N R ε C B L c)
    (hB : 1 ≤ B) (hL : 0 ≤ L)
    (hu : ∀ s n S, base ∘ Profile.test U s n (S := S) = mean (q s n) S)
    (k : ℕ) (η : ℝ) (he : 0 < η) :
    ∃ M ≥ (1:ℝ), ∀ᶠ s in l, ∀ t, F.size t ≤ P s →
      ∀ j ∈ Icc (Meet.Weight.start C (F.size t)) (N s),
      ∀ x, ‖x‖ ≤ 1 →
        Controlled t ε j k (probe b G s j t x) (allowance B L) (M * exp (η*j)) := by
  choose D hD hd using fun i => h i η he
  obtain ⟨M,hM,hm⟩ := Survey.moment (b := a) U hB hL hD he k
  refine ⟨M,hM,?_⟩
  filter_upwards [hv,(eventually_all_finset (range (k+1))).mpr (fun i _ => hd i)]
    with s hs hu' t ht j hj x hx w hw
  obtain ⟨v,_,hz⟩ := hs t ht
  have hp := hz j hj w hw
  have hl : (marks b t j w).length ≤ j := (marks_length w).trans_le hw.length
  have h₁ := hm K (Y j) m (marks b t j w) s (-(j:ℤ)) (q s (-(j:ℤ))) x j hl
    (hu _ _ _) hp.1 hp.2.subword (fun i hi => hu' i hi t ht j hj x hx w hw)
  rw [marks_length] at h₁
  exact h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact
end
