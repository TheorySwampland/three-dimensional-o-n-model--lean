module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Graph
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Extension
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Elevate.Result

/-! A local route to an original site in the two-layer graph. The change
of radii supplies the gap along every edge of the route. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word

open PhaseDiagram MeasureTheory Four.Stream
open scoped ENNReal

variable {N : ℕ+} {V E J : Type} {s L : ℝ} {G : Graph N V E}
  {p : Profile N V E} {X : Finset V} {Y : Finset E} {i : V} {k m : ℕ}
  {q : XY.Charge (Table V E)} {ξ : J → XY.Charge (Table V E)} {b : J → ℝ}

structure Lift (G : Graph N V E) (X : Finset V) (Y : Finset E) (i : V) (k : ℕ)
    (q : XY.Charge (Table V E)) (m : ℕ) : Prop where
  cover : Elevate.Covers G X Y
  origin : i ∈ X
  path : ∃ l : List (Link E × Bool), l.length ≤ m ∧
    (∀ a ∈ l, Elevate.Active G X Y a.1.2) ∧ q * route (graph G) l = anchor i k

theorem rates_nonneg (G : Graph N V E) (hs : 0 < s) (hp : Positive p) (e : Link E) :
    0 ≤ rates G s p e :=
  Leaf.strength_nonneg (α := G.α p e.1) (T := fun a => p.2 (a, e.1))
    (fun _ => mul_nonneg (norm_nonneg _) (hp.1 _).le) hs (fun _ => (hp.2 _).le) e.2

theorem amplitude_nonneg (G : Graph N V E) (p : Profile N V E) (i : V) (k : ℕ) :
    0 ≤ amplitude G p i k := by unfold amplitude; positivity

variable [DecidableEq V] [DecidableEq E]

theorem amplitude_floor (G : Graph N V E) (s : ℝ) (hL : 4 ≤ L)
    (Y : Finset E) (p : Profile N V E) (hi : i ∈ X) (k : ℕ) :
    1 ≤ L ^ (8 * k) * amplitude G (Elevate.change G s L X Y p) i k := by
  have hl := Elevate.cutoff_pos hL
  have h₁ := mul_le_mul (Elevate.origin_le G s hL Y p hi true)
    (Elevate.origin_le G s hL Y p hi false) (by positivity) (norm_nonneg _)
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₁ k)
    (pow_pos hl (8 * k)).le
  refine le_trans ?_ h₂
  rw [pow_mul, ← mul_pow]
  have he : L ^ 8 * (L⁻¹ ^ 4 * L⁻¹ ^ 4) = 1 := by field_simp
  rw [he, one_pow]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
