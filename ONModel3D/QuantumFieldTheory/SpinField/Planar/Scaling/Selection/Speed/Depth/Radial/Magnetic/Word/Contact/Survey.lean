module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Ordinary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Depth

/-! Use exactly the code of a ready multiset for the ring survey,
including both the true and the short-template reference units. -/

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


def marks (b : Book κ) (t : F.Tone) (j : ℕ) (w : Words t) :=
  Short.code b.unit (Signal.step F j) F.period F.ratio.val (scene t) w

omit [DecidableEq κ] [Fintype κ] in
theorem marks_length (w : Words t) : (marks b t j w).length = w.card :=
  Short.length ..

def Restoring (K : Channel a A) (Y : ℕ → Signal.Mark → ℕ × Finset Site)
    (m : Fin 2 → A → ℝ) (q : ℕ → ℤ → Letters A) (b : Book κ) (t : F.Tone)
    (s j : ℕ) (r : Realization b t) (ε B L c : ℝ) :=
  ∀ w, Ready ε t j w →
    let Z := Survey.panel K (Y j) m (marks b t j w)
    Z.Positive (mean (q s (-(j:ℤ))) Z.sites) ∧
      Z.Restores (mean (q s (-(j:ℤ))) Z.sites) (r.point w) j B L c

variable (h : Restoring K Y m q b t s j r ε B L c)
    (hB : 1 ≤ B) (hL : 0 ≤ L) (hc : 0 < c)
    (hu : ∀ s n S, base ∘ Profile.test U s n (S := S) = mean (q s n) S)

include h hu hB hL hc in
theorem Restoring.initial (x : X) :
    Initial b t ε j r (probe b G s j t x) (allowance B L) (exp (-c*j)) := by
  have hp (w : Words t) (hw : Ready ε t j w) :
      |coeff 0 (probe b G s j t x w)| ≤ allowance B L^(w.card+1) ∧
      |r.point w| ≤ allowance B L^(w.card+1) ∧
      |coeff 0 (probe b G s j t x w) - r.point w| ≤ exp (-c*j) * allowance B L^(w.card+1) := by
    have hz := Survey.zeroth K (Y j) m (marks b t j w) U s (-(j:ℤ)) Q x
      hB hL hc (hu _ _ _) (h w hw).1 (h w hw).2
    rw [marks_length] at hz
    exact hz
  exact ⟨fun w hw => (hp w hw).1,fun w hw => (hp w hw).2.1,fun w hw => (hp w hw).2.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact
end
