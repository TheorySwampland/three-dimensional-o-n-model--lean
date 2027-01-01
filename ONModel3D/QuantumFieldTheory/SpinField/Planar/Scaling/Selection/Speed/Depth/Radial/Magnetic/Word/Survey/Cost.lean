module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Load
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Recover

/-! Pass the survey moment estimates to each weighted coefficient
of the original series, retaining the same per-leg constant
at every order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open Finset Reference
open Meet.Erase (inputs rows)
open UniqueCFT.Report (Law)
open Signal (Mark)
open Profile (Panel)
open scoped Classical

variable {A : Type} [Fintype A] {b : ℕ} (K : Channel b A)
    (Y : Signal.Mark → ℕ × Finset Site) (m : Fin 2 → A → ℝ)
    (w : List Signal.Mark)
open WordJet (Direction testNorm)
open PowerSeries
open Profile (base unitSeries gauge test)
open Meet.Mixing (mean)
open Density (mass)
variable [MeasurableSpace A]
    {X σ : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (U : ℤ → Expansion σ A X) (s : σ) (n : ℤ)
    (p q : Letters A) (x : X) (k d : ℕ)
local notation "V" => sites K Y w
local notation "G" => Profile.test U s n
local notation "Q" => base ∘ G
local notation "P" => mean p V
local notation "T" => panel K Y m w

variable (hq : (panel K Y m w).Positive (base ∘ Profile.test U s n))
    (hu : (panel K Y m w).Positive (mean p (sites K Y w)))
    (h₀ : base ∘ Profile.test U s n = mean q (sites K Y w))

local notation "W" => Panel.ordinary T G P (Profile.test_graded U s n) hq hu

include h₀ in
theorem individual {H r : ℝ} (h : Paid K Y m w U s n q (r^2 • x) k (Profile.degree k*d) H) :
    ((W).table x).Individual r k d (Profile.rootCost k ^ (Profile.degree k*d) * H) :=
  Profile.individual W le_rfl r x d (paid K Y m w U s n p q _ _ _ hq hu h₀ h)

omit [MeasurableSpace A] in
theorem panel_card : (T).legs.card = w.length := by
  change (univ : Finset (Index w)).card = _
  simp [Index]

variable {D B ε : ℝ}

theorem coefficient (hB : 1 ≤ B) (hD : 1 ≤ D) (he : 0 < ε) (k : ℕ) :
    ∃ H ≥ (1:ℝ), ∀ (K : Channel b A) (Y : Signal.Mark → ℕ × Finset Site)
      (m : Fin 2 → A → ℝ) (w : List Signal.Mark) (s : σ) (n : ℤ)
      (q : Letters A) (x : X) (J : ℕ), w.length ≤ J →
      let F₀ := panel K Y m w
      let g := Profile.test U s n (S := sites K Y w)
      base ∘ g = mean q F₀.sites → F₀.Positive (mean q F₀.sites) →
      WordJet.Subword F₀.atoms (fun o => mean q F₀.sites (F₀.joint o)) F₀.legs
        (fun o i => |F₀.score (mean q F₀.sites) o i|) B →
      Paid K Y m w U s n q x k (Profile.degree k*(4*k)) (D * Real.exp (ε*J)) →
      |coeff k (F₀.series g x)| ≤ H * Real.exp (ε*J) * (2*B)^(w.length+1) := by
  obtain ⟨H,hH,hm⟩ := Profile.envelope (X := X) hB hD he k
  refine ⟨H,hH,?_⟩
  intro K Y m w s n q x J hl F₀ g heq hp hs hh
  have hq' : F₀.Positive (base ∘ g) := heq.symm ▸ hp
  let V₀ := F₀.ordinary g _ (Profile.test_graded U s n) hq' hp
  have hc : V₀.legs.card = w.length := panel_card K Y m w
  rw [← F₀.ordinary_eq g _ (Profile.test_graded U s n) hq' hp,← hc]
  refine hm J V₀ x (hc.trans_le hl) ?_
    (paid K Y m w U s n q q x k _ hq' hp heq hh)
  change WordJet.Subword F₀.atoms (fun o => (base ∘ g) (F₀.joint o)) F₀.legs
    (fun o i => |coeff 0 (((V₀.table x).leg o i).f)|) B
  have hx (o : F₀.Ω) (i : F₀.I) : coeff 0 (((V₀.table x).leg o i).f) =
      F₀.score (mean q F₀.sites) o i := by
    exact (F₀.start_score g _ (Profile.test_graded U s n) hq' hp x o i).trans
      (congrArg (fun u => F₀.score u o i) heq)
  simp only [hx,heq]
  exact hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
