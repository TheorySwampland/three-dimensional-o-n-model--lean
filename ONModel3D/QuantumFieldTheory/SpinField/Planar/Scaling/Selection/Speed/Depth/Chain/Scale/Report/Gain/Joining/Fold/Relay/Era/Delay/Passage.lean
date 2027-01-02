module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Delay.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Physical
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Pass from the finite measured systems to the signed-time renewal inequality, choosing the depth and the small growth rate in that order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Delay

open Filter Asymptotics Finset Meet Network Selection.Path Selection.Path.Series
open Real (exp)
open scoped Classical Topology

variable {X ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype ι]
    {w J : ℕ → ℝ} {b D M s k j : ℕ}
    {K : ℕ → ℕ → Family ℕ X (Flow.Column X (ι → ℝ))}

open Lag.Axis (fee)
open WordJet

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Flow.Frame κ} {N : Flow.Tuning κ} {r : ℕ} {o : F.Tables} {V : Flow.Family → ℝ}
    (B : F.Solvable ι N r o V) (u : Flow.Wide)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : Family ℕ X (Meet.Resolvent.Sequence (X × (E →L[ℝ] ℝ))))
    (p : Family ℕ X (Table.Map F.Tone))
    (U : ℕ → Family ℕ X (Flow.Column X (ι → ℝ))) (d : ℕ → ℕ)


variable {g : Filter ℕ} {ρ σ : ℝ}

set_option maxHeartbeats 2800000
set_option maxRecDepth 6144

def Source (g : Filter ℕ) (w : ℕ → ℝ) (K : ℕ → ℕ → Family ℕ X (Flow.Column X (ι → ℝ))) :=
  ∀ k, ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ M b : ℕ, 1 ≤ b → ∀ᶠ D in atTop,
    ∀ σ ∈ Set.Ioo (0:ℝ) 1, ∃ d, ∀ᶠ s in g,
    ∀ x, ‖x‖ ≤ 1 → ∀ y, ‖y‖ ≤ 1 → Recorded B u R p w K ρ σ b (D*b) d k M s x y

theorem passage (hw : PositiveScale g w) (hJ : Depth.Common g w J)
    (hn : (fun s => w (s+1)) =O[g] w) (hK : RefinedField g w J K)
    (hpaid : F.Paid N F.bound) (ho : Tendsto (fun s => origin (p s)) g (𝓝 (F.slice o u.width)))
    (hs : Source B u R p g w K)
    (hp : ∀ k M b : ℕ, 1 ≤ b → ∀ᶠ s in g,
      ∀ x, ‖x‖ ≤ 1 → ∀ a, Projected B u R p w b s k M x a) (k M : ℕ) :
    ∀ᶠ b in atTop, ∃ A ≥ (0:ℝ), ∀ᶠ s in g, ∀ (x y : X) (i : ι),
      |rawColumn w J K 0 s k (fun _ => x) y i -
        Lag.Clock.actualArms B u R p (rawColumn w J K) (depth w b) s k x y i| ≤
        A * ‖w s ^ M * ‖x‖ ^ k‖ * ‖y‖ := by
  obtain ⟨ρ,hρ,hr,h₀⟩ := hs k
  filter_upwards [eventually_ge_atTop 1,Window.geometric hw hρ hr (M+2)] with b hb ht
  have hm := Window.multiply hb
  have he := hm.eventually (Window.decay hw zero_lt_one (M+2))
  have hu := hm.eventually (Window.rows hw hJ hn hK b F.long k (M+2))
  have hl := hm.eventually (Window.reserve hw F b)
  obtain ⟨D,hD,h₁,h₂,h₃,h₄⟩ := ((hm.eventually_ge_atTop 1).and
    (he.and (hu.and (hl.and (h₀ M b hb))))).exists
  obtain ⟨σ,hσ,hA⟩ := Window.rate hw (D*b)
  obtain ⟨d,hd⟩ := h₄ σ hσ
  have hc := Project.cost_nonneg B k hr
  refine ⟨Project.cost B k ρ * exp 1^2,mul_nonneg hc (sq_nonneg _),?_⟩
  filter_upwards [hw.pos,hw.zero.eventually_le_const zero_lt_one,ht,h₁,h₂,hA,hd,
    Window.length hw hD h₃ hσ.1 d,hp k M b hb,
    Reconcile.Projection.physical R B u hw hJ hn hpaid ho b]
    with s hw₀ hw₁ ht' hd' hu' hA' hs' hl' hp' hm'
  apply unrestricted B u R p (rawColumn w J K) (depth w b) s k
  intro x hx y hy a
  exact restore B u R p x y a hx hy hσ.1 hρ hr hw₀ hw₁ hd' ht' hA' hl' hu' (hs' x hx y hy)
    (fun l hl => (hm' l hl k).2) (hp' x hx a)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Delay
end
