module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Spot.Frame
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Choose.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Bands.Result

/-! Both tests satisfy the same pointwise comparison on a lift. The terminal tail is evaluated at one fourth of its original threshold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spot

open Finset MeasureTheory PhaseDiagram LeeYang
open Four.Stream
open Leaf (Side corner)
open scoped ENNReal ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ C R b s h δ y θ : ℝ}
variable (G : Graph N V E)

variable [DecidableEq V] [DecidableEq E]

open Integrate (Mark Pair)

variable [Fintype V] [Fintype E] {G} {t : E → ℝ} {B : ℝ}

def constant (N : ℕ+) (β : ℝ) := 2 * price N β * (8 * Choose.cost β)

theorem one_le_constant (N : ℕ+) (β : ℝ) : 1 ≤ constant N β := by
  have hp : 1 ≤ price N β :=
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans (le_add_of_nonneg_right (Disc.cost_pos _).le)
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hp)
    (one_le_mul_of_one_le_of_one_le (by norm_num) (Choose.one_le_cost _))

/-- The only property required of the test pair. -/
def Matched (G : Graph N V E) (C s : ℝ) (j : Site V E) (F H : Snapshot N V E → ℝ) : Prop :=
  ∀ {δ}, Allow C δ → ∀ x x' : Snapshot N V E,
    level G C j x.1 ≤ size C →
    level G C j x'.1 ^ 2 = (1-δ) * level G C j x.1 ^ 2 + δ →
    (∀ l, l ≠ j → value G l x'.1 true = value G l x.1 true) → x'.2 = x.2 →
    (∀ i, G.T x.1 s x.2 true i ∈ Set.Icc (1/2:ℝ) 2) →
    (∀ i, G.T x'.1 s x'.2 true i ∈ Set.Icc (1/2:ℝ) 2) → F x ≤ 8 * H x'

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] in
theorem matched_one (G : Graph N V E) (C s : ℝ) (j : Site V E) :
    Matched G C s j (fun _ => 1) (fun _ => 1) := by
  intro δ h x x' _ _ _ _ _ _
  norm_num

theorem matched_tail (G : Graph N V E) (u : E → ℝ) (C : ℝ) (hs : 0 < s) (B : ℝ) (j : Site V E) :
    Matched G C s j (tail G u s B j) (tail G u s (B/4) j) :=
  fun h _ _ => Stretch.compare G u hs B j h

omit [Fintype V] [Fintype E] in
theorem frame_change (h : Allow C δ) (θ : ℝ) (neg : Bool) (j : Site V E)
    (I : Finset E) (p : Pair N V E m) (k : Fin m) :
    let x := frame G θ k (Bands.output G I p)
    let x' := frame G θ k (Bands.output G I (couple G C δ θ neg j I p))
    level G C j x'.1 ^ 2 = (1-δ) * level G C j x.1 ^ 2 + δ ∧
      (∀ l, l ≠ j → value G l x'.1 true = value G l x.1 true) ∧ x'.2 = x.2 := by
  rw [output]
  exact ⟨level_move G h θ neg j _,fun _ hl => turned_other G hl _ C δ θ neg,rfl⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spot
end
