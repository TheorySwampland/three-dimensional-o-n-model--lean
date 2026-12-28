module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Realization

/-! The pair and triangle contributions use a single local table.
The ordinary moment bound includes every ordered tuple and direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open QFTInfra.Foundation Fixed.Construction Fixed.Construction.Mesh
open Fixed.Construction.Response.Root (Weight)
open Fixed.Construction.Posterior

variable {I : Type} [Fintype I] {T : Table I} {μ : FieldLaw 2} {x : Point 2}
    {c B r M L : ℝ} {w : Weight I}

def layerCost (I : Type) [Fintype I] (c B M L : ℝ) :=
  Grid.dimension I ^ 3 * ((6:ℝ)^3 * ((L * M^3) * (cost c B * Grid.dimension I ^ 4)))

theorem layerCost_nonneg (I : Type) [Fintype I] (hc : 0 < c) (hB : 1 ≤ B)
    (hM : 0 ≤ M) (hL : 0 ≤ L) : 0 ≤ layerCost I c B M L := by
  have := cost_pos hc hB
  have := Grid.dimension_pos I
  unfold layerCost
  positivity

theorem Table.Valid.realizes_read (h : T.Valid μ c B) (hm : RegularLaw μ)
    (hs : T.Supported x r) (n : ℕ) (i : Fin n → I) (b : Fin n → Axis) :
    Realizes μ x r (cost c B * Grid.dimension I ^ 4) (T.read μ n i b) :=
  ⟨(h.memLp n i b).toLp _, (h.memLp n i b).coeFn_toLp, h.local_read hm hs n i b⟩

private theorem card_slots (n : ℕ) (hn : n ≤ 3) :
    (Fintype.card (Fin n → I) : ℝ) ≤ Grid.dimension I ^ 3 := by
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (Grid.card_le_dimension I) n).trans
    (pow_le_pow_right₀ (Grid.one_le_dimension I) hn)

private theorem card_directions (n : ℕ) (hn : n ≤ 3) :
    (Fintype.card (Fin n → Axis) : ℝ) ≤ 6 ^ 3 := by
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  have he : (Fintype.card Axis : ℝ) = 6 := by norm_num [Axis]
  rw [he]
  exact pow_le_pow_right₀ (by norm_num) hn

theorem Table.Valid.realizes_layer (h : T.Valid μ c B) (hm : RegularLaw μ)
    (hs : T.Supported x r) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hw : Response.Root.Bounded T.layout M L w) (n : ℕ) (hn : n ≤ 3) :
    Realizes μ x r (layerCost I c B M L) (T.layer μ M w n) := by
  classical
  let C := cost c B * Grid.dimension I ^ 4
  have hc : 0 ≤ C := mul_nonneg (cost_pos h.rate h.bound).le (by positivity)
  have h₁ (i : Fin n → I) :
      Realizes μ x r ((6:ℝ)^3 * ((L*M^3) * C))
        (fun ω => if Grid.Included T.layout M n i then
          ∑ b : Fin n → Axis, w n i b * T.read μ n i b ω else 0) := by
    by_cases hi : Grid.Included T.layout M n i
    · simp only [ite_eq_left hi]
      exact (Realizes.sum (fun b => (h.realizes_read hm hs n i b).mul
        (hw n hn i hi b))).mono (mul_le_mul_of_nonneg_right (card_directions n hn) (by positivity))
    · simp only [ite_eq_right hi]
      exact Realizes.zero (by positivity)
  have h₂ := (Realizes.sum h₁).mono
    (mul_le_mul_of_nonneg_right (card_slots (I := I) n hn) (by positivity))
  have h₃ : |(n.factorial : ℝ)⁻¹| ≤ 1 := by
    rw [abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos n)
  exact (h₂.mul h₃).mono (by rw [one_mul]; exact le_rfl)

theorem Table.Valid.realizes_root (h : T.Valid μ c B) (hm : RegularLaw μ)
    (hs : T.Supported x r) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hw : Response.Root.Bounded T.layout M L w) :
    Realizes μ x r (2 * layerCost I c B M L) (T.rootRead μ M w) := by
  rw [two_mul]
  exact (h.realizes_layer hm hs hM hL hw 2 (by decide)).add
    (h.realizes_layer hm hs hM hL hw 3 le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
