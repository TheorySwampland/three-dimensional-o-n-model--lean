module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Load

/-! Relative totals of a marked chain. The prefix total evaluates the next stage at the radii of the last mark. The final total evaluates a function of the radii after the complete path. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order

open MeasureTheory
open Bridge Bridge.Chain
open scoped ENNReal
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Bridge.Graph I E)
  {σ τ φ : I → ℝ≥0∞} {q r : I → ℝ} {u : I} {Φ Ψ : I → Reading I} {X Y : Reading I}
  {l m : List (I → ℝ≥0∞)}

/-- The total of the stage Φ after the marks l, relative to the vacuum. -/
def mass (σ : I → ℝ≥0∞) (l : List (I → ℝ≥0∞)) (Φ : I → Reading I) (q : I → ℝ) : ℝ≥0∞ :=
  start σ (walk g l fun u r => Φ u r * Z g r) q / Z g q

/-- The total of a function X of the final radii over the marked paths from σ to τ. -/
def final (σ : I → ℝ≥0∞) (l : List (I → ℝ≥0∞)) (τ : I → ℝ≥0∞) (X : Reading I) (q : I → ℝ) :
    ℝ≥0∞ :=
  start σ (walk g l (stop g τ fun s => X s * Z g s)) q / Z g q

/-- The mass of the marked paths from σ to τ. -/
def load (σ : I → ℝ≥0∞) (l : List (I → ℝ≥0∞)) (τ : I → ℝ≥0∞) (q : I → ℝ) : ℝ≥0∞ :=
  mass g σ l (leg g τ) q

omit [DecidableEq I] in
theorem start_mono {A B : I → Reading I} (h : ∀ a, A a q ≤ B a q) : start σ A q ≤ start σ B q :=
  Finset.sum_le_sum fun a _ => mul_le_mul_right (h a) _

omit [DecidableEq I] in
theorem start_congr {A B : I → Reading I} (h : ∀ a, A a q = B a q) : start σ A q = start σ B q :=
  Finset.sum_congr rfl fun a _ => congrArg _ (h a)

theorem mass_mono (hq : 0 ≤ q) (h : ∀ u r, 0 ≤ r → r ≤ q → Φ u r ≤ Ψ u r) :
    mass g σ l Φ q ≤ mass g σ l Ψ q :=
  ENNReal.div_le_div_right (start_mono fun a =>
    walk_mono g l hq (fun u r h₀ h₁ => mul_le_mul_left (h u r h₀ h₁) _) a) _

theorem mass_congr (hq : 0 ≤ q) (h : ∀ u r, 0 ≤ r → r ≤ q → Φ u r = Ψ u r) :
    mass g σ l Φ q = mass g σ l Ψ q :=
  le_antisymm (mass_mono g hq fun u r h₀ h₁ => (h u r h₀ h₁).le)
    (mass_mono g hq fun u r h₀ h₁ => (h u r h₀ h₁).ge)

omit [DecidableEq I] in
theorem measurable_stage (hΦ : ∀ u, Measurable (Φ u)) (u : I) :
    Measurable fun r => Φ u r * Z g r := (hΦ u).mul (measurable_Z g)

theorem mass_sum {K : Type*} (T : Finset K) {Φ : K → I → Reading I}
    (hΦ : ∀ k u, Measurable (Φ k u)) :
    mass g σ l (fun u r => ∑ k ∈ T, Φ k u r) q = ∑ k ∈ T, mass g σ l (Φ k) q := by
  simp only [mass,start,Finset.sum_mul]
  rw [ENNReal.div_eq_inv_mul]
  simp only [walk_sum g l T (fun k u => measurable_stage g (hΦ k) u),ENNReal.div_eq_inv_mul]
  rw [← Finset.mul_sum,Finset.sum_comm]
  simp only [Finset.mul_sum]

theorem mass_add (hΦ : ∀ u, Measurable (Φ u)) (Ψ : I → Reading I) :
    mass g σ l (fun u r => Φ u r + Ψ u r) q = mass g σ l Φ q + mass g σ l Ψ q := by
  simp only [mass,start,add_mul,walk_add g l (measurable_stage g hΦ),mul_add,
    Finset.sum_add_distrib,ENNReal.add_div]

theorem mass_scale (hΦ : ∀ u, Measurable (Φ u)) (c : ℝ≥0∞) :
    mass g σ l (fun u r => c * Φ u r) q = c * mass g σ l Φ q := by
  simp only [mass,start,mul_assoc,walk_scale g l (measurable_stage g hΦ),mul_left_comm _ c,
    ← Finset.mul_sum,mul_div_assoc]

/-- The total grows with every mark. -/
theorem walk_under (hq : 0 ≤ q) (h : List.Forall₂ (· ≤ ·) l m) (Φ : I → Reading I) (u : I) :
    walk g l Φ u q ≤ walk g m Φ u q := by
  induction h generalizing u q with
  | nil => exact le_rfl
  | cons hφ _ ih => exact hop_mono g hφ hq (fun y _ h₀ _ => ih h₀ y) u

theorem mass_under (hq : 0 ≤ q) (h : List.Forall₂ (· ≤ ·) l m) : mass g σ l Φ q ≤ mass g σ m Φ q :=
  ENNReal.div_le_div_right (start_mono fun a => walk_under g hq h _ a) _

/-- The last mark, read in the graph after the earlier ones. -/
theorem load_append (hq : 0 ≤ q) (l : List (I → ℝ≥0∞)) (φ : I → ℝ≥0∞) :
    load g σ (l ++ [φ]) τ q = mass g σ l (fun u r => ∑ y, φ y * beat g τ u y r) q := by
  refine congrArg (· / Z g q) (start_congr fun a => ?_)
  rw [walk_append]
  refine walk_congr g l hq (fun u r h₀ _ => ?_) a
  rw [← hop_stop g h₀]
  exact walk_congr g [φ] h₀ (fun y s hs _ => (stop_leg g hs τ y).symm) u

theorem final_one (hq : 0 ≤ q) : final g σ l τ (fun _ => 1) q = load g σ l τ q := by
  refine congrArg (· / Z g q) (start_congr fun a => walk_congr g l hq (fun u r h₀ _ => ?_) a)
  simp only [one_mul]
  exact stop_leg g h₀ τ u

/-- The same chain read from its other end. -/
theorem final_reverse (hX : Measurable X) :
    final g σ l τ X q = final g τ l.reverse σ X q :=
  congrArg (· / Z g q) (reverse g σ l τ (hX.mul (measurable_Z g)) q)

theorem load_reverse (hq : 0 ≤ q) : load g σ l τ q = load g τ l.reverse σ q := by
  rw [← final_one g hq,← final_one g hq,final_reverse g measurable_const]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
end
