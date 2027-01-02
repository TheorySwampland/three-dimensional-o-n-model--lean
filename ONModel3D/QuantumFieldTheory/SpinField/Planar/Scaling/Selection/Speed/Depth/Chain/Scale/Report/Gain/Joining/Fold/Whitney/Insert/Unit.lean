module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Insert.Reserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Insert.Sum

/-! Use a common depth in the two inverse pair tests and retain their comparison after the change of argument. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Insert

set_option maxHeartbeats 1850000
set_option maxRecDepth 4096

open Filter Finset Asymptotics WordJet PowerSeries Critical Reference
open Meet (PositiveScale depth window)
open Meet.Weight (Room)
open TreeJet (Baseline Consistent Production late late_high)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Relay.Positive (Range divisor)
open Lag.Recenter (room room_positive included)
open Real (exp)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X} {mark : Fin 2 → A → ℝ}
    {m D : ℕ} {g : Filter ℕ} {w : ℕ → ℝ} {N : ℕ → ℕ} {δ : ℕ → X}

variable {σ : Type*} {f : Filter σ} {s j t n : σ → ℕ}
    {a : σ → ℝ} {x y : σ → X}

variable {P : ℕ → ℝ}

theorem Switched.compare (h : Switched g w δ m mark U) (hc : Invoice g N m mark U)
    (hw : PositiveScale g w) (hd : δ =O[g] w) (hn : Tendsto (· + 1) g g)
    (h₀ : Room g w P N) (h₁ : Room g w (P ∘ (· + 1)) (N ∘ (· + 1)))
    (hs : Tendsto s f g) (hD : 1 ≤ D) (hj : j = depth w D ∘ s)
    (hr : ∀ᶠ u in f, Range m (j u) (n u))
    (hy : ∀ᶠ u in f, ‖y u‖ ≤ w (s u)) :
    Compared f (w ∘ s)
      (fun u => divisor mark U (s u) (-(j u:ℤ)) (δ (s u)+y u) (n u))
      (fun u => divisor mark U (s u+1) (-(j u:ℤ)) (y u) (n u)) := by
  subst j
  have ha : PositiveScale f (w ∘ s) := ⟨hs.eventually hw.pos,hw.zero.comp hs⟩
  have hy₀ : y =O[f] (w ∘ s) := IsBigO.of_norm_eventuallyLE hy
  have hj := (Read.depth_top hw hD).comp hs
  have hh := hs.eventually (hw.upper_depth D)
  refine ⟨hc.cost ha hs hj hh (hs.eventually (h₀.interior D)) hr ((hd.comp_tendsto hs).add hy₀),
    hc.cost ha (hn.comp hs) hj hh (hs.eventually (h₁.interior D)) hr hy₀,?_⟩
  intro L
  filter_upwards [h D hD L] with k hk
  refine IsBigO.of_norm_eventuallyLE ?_
  filter_upwards [hs.eventually hk,hr,hy] with u hu he hv
  rw [Real.norm_eq_abs]
  exact hu _ he _ hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Insert
end
