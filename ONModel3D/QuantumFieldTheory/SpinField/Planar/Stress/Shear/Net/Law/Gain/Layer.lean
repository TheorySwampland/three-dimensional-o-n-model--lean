module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Gain.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Layer

/-! A polynomial fourth moment for every weighted pair and triangle
table at its own cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open QFTInfra.Foundation Fixed.Construction Fixed.Construction.Mesh
open Fixed.Construction.Response.Root (Weight)
open Fixed.Construction.Posterior

namespace Gain

variable {I : Type} [Fintype I] {T : Table I} {μ : FieldLaw 2}
    {c B M L : ℝ} {w : Weight I}

theorem windowCost_nonneg (hc : 0 < c) (hB : 1 ≤ B) (N : ℝ) :
    0 ≤ windowCost c B N := by
  have := momentCost_pos hc hB 24
  unfold windowCost
  positivity

def layerFourth (c B M L N : ℝ) :=
  (N^3)^4 * (((6:ℝ)^3)^4 * ((L * M^3)^4 * windowCost c B N))

theorem layer (h : T.Valid μ c B)
    (hw : Response.Root.Bounded T.layout M L w) (n : ℕ) (hn : n ≤ 3) :
    Fourth μ.toMeasure (T.layer μ M w n) (layerFourth c B M L (Grid.dimension I)) := by
  classical
  let C := windowCost c B (Grid.dimension I)
  have hc : 0 ≤ C := windowCost_nonneg h.rate h.bound _
  have he : (Fintype.card (Fin n → Axis) : ℝ) ≤ 6 ^ 3 := by
    rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
    have he : (Fintype.card Axis : ℝ) = 6 := by norm_num [Axis]
    rw [he]
    exact pow_le_pow_right₀ (by norm_num) hn
  have ha : (Fintype.card (Fin n → I) : ℝ) ≤ Grid.dimension I ^ 3 := by
    rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (Grid.card_le_dimension I) n).trans
      (pow_le_pow_right₀ (Grid.one_le_dimension I) hn)
  have h₁ (i : Fin n → I) :
      Fourth μ.toMeasure (fun ω => if Grid.Included T.layout M n i then
          ∑ b : Fin n → Axis, w n i b * T.read μ n i b ω else 0)
        (((6:ℝ)^3)^4 * ((L*M^3)^4*C)) := by
    by_cases hi : Grid.Included T.layout M n i
    · simp only [ite_eq_left hi]
      have hu (b) : Fourth μ.toMeasure (T.read μ n i b) C :=
        window h.rate h.bound h.signal h.velocity n i b
      exact (Fourth.sum (fun b => (hu b).mul (hw n hn i hi b))).mono
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he 4) (by positivity))
    · simp only [ite_eq_right hi]
      exact Fourth.zero (by positivity)
  have h₂ := (Fourth.sum h₁).mono (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) ha 4) (by positivity))
  have h₃ : |(n.factorial : ℝ)⁻¹| ≤ 1 := by
    rw [abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos n)
  exact (h₂.mul h₃).mono (by rw [one_pow,one_mul]; exact le_rfl)

theorem root (h : T.Valid μ c B)
    (hw : Response.Root.Bounded T.layout M L w) :
    Fourth μ.toMeasure (T.rootRead μ M w) (16 * layerFourth c B M L (Grid.dimension I)) :=
  ((layer h hw 2 (by decide)).add (layer h hw 3 le_rfl)).mono (by linarith)

end Gain

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
