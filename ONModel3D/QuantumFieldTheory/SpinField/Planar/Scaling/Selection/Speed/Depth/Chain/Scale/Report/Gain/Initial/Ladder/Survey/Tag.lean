module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Cell.Tag
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Label.Sample
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose the tag amplitude before either finite alphabet.
Every sufficiently large aligned block then estimates every row at
its own width, uniformly in the free reference volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Survey

open MeasureTheory StatisticalMechanics Filter
open Critical (RealTest)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Match (Rates)
open Recovery.Layer.Match.Stair (Marked Region multiplier)
open Recovery.Layer.Band.Tree (combine grouped)
open Recovery.Letter (Sensor Word)
open Recovery.Letter.Piece (Row read)
open Recovery.Letter.Tag (Bits mark)
open Cell (Aligned tags count)
local notation "Ω" => SpinConfiguration 2

variable {ν : State} {q r l n : ℕ} {Δ a t ξ b : ℝ}
    {A : Type} [Fintype A]

def Tracks (ν : State) (q r n : ℕ) (Δ b ξ : ℝ) (P : Sensor (A × Bits) 0 l) : Prop :=
  ∃ s : ℝ, |s-1| ≤ 3*ξ ∧
    ∀ {π : State} {i : Site}, Region π 0 (combine n l) i → ∀ j : Row q r × Fin 2,
      (∫ σ, Recovery.Layer.Match.Draw.error (grouped P n) i (fun x => tags q r Δ b n (fun d => (x d).2) j)
        (fun τ => s * read ν 0 (combine n l) q r i τ j) σ ∂π.toMeasure) ≤ ξ

private theorem offset {z c : ℝ} (ha : 0 < a) (h : |c-a| ≤ a*ξ)
    (hz : |z-1| ≤ ξ) (hz' : |z| ≤ 2) : |c*(z/a)-1| ≤ 3*ξ := by
  have h' : |(c-a)/a| ≤ ξ := by
    rw [abs_div,abs_of_pos ha,div_le_iff₀ ha,mul_comm]
    exact h
  rw [show c*(z/a)-1 = (c-a)/a*z+(z-1) by field_simp; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have he := mul_le_mul h' hz' (abs_nonneg z) ((abs_nonneg _).trans h')
  linarith only [he,hz]

theorem tracks {ψ : RealTest} {α C K U V e : ℝ}
    (hr : Rates ν K U V) (hg : Growth ν α C) (ht : Current.BoundedTwist)
    (h₀ : 0 < ψ 0) (hp : ∀ x, 0 ≤ ψ x) (he : 0 < e)
    (hq : 0 < q) (hr' : 0 < r) (hξ : 0 < ξ) (hξ' : ξ ≤ 1) :
    ∃ t₀ > (0:ℝ), ∀ t > (0:ℝ), t ≤ t₀ →
    ∃ b > (0:ℝ), ∃ δ > (0:ℝ), ∃ l₀ : ℕ, ∀ᶠ n : ℕ in atTop,
      ∀ {A : Type} [Fintype A] {l : ℕ} {P : Sensor (A × Bits) 0 l} {F : Fin 2 → Ω → ℝ},
        1 ≤ l → l₀ ≤ l → Marked ν ψ e t δ P mark F → Aligned q r n →
        |multiplier ν n l ((width n:ℝ)^Δ) - 1| ≤ ξ → Tracks ν q r n Δ b ξ P := by
  obtain ⟨t₀,ht₀,hu⟩ := Label.sampled hr hg ht h₀ hp he hξ
  refine ⟨t₀,ht₀,fun t ht ht' => ?_⟩
  obtain ⟨a,ha,δ,hδ,l₀,h⟩ := hu t ht ht'
  have hb := div_pos (Cell.count_pos hq hr') ha
  refine ⟨count q r/a,hb,δ,hδ,l₀,?_⟩
  filter_upwards [h _ _ hb hξ] with n hn
  intro A _ l P F hl hl' hm hcell hz
  obtain ⟨c,hc,hx⟩ := hn hl hl' hm
  let z := (width n:ℝ)^Δ
  have hz' : |multiplier ν n l z| ≤ 2 := by
    have := (abs_le.mp hz)
    rw [abs_le]
    constructor <;> linarith only [this.1,this.2,hξ']
  refine ⟨c*(multiplier ν n l z/a),offset ha hc hz hz',?_⟩
  intro π i hi j
  have hw := hx hz' hi (w := Cell.stencil n j.1 (count q r/a))
    (fun d _ => Cell.stencil_bound hb _ d) j.2
  simp_rw [Cell.target_eq hg.free hcell,← mul_assoc] at hw
  exact hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Survey
end
