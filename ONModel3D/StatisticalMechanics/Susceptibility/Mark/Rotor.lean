module

public import ONModel3D.StatisticalMechanics.Susceptibility.Mark.Pair
import all ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Conditional
import all ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Rotor

/-! In the two-block decomposition the same-sign reading is the radius product
times the cosine of a sum of angles. Its conditional mean increases with all
first-block radii. The complementary two-point reading decreases. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Mark

open PhaseDiagram
open QuantumFieldTheory.SpinField.OrderedPhase.Radial
open QuantumFieldTheory.SpinField.Critical.AxialComparison
open scoped unitInterval

variable {N : ℕ+} {V E : Type} {i k : Fin N}

/-- The first block is exactly the indicated pair of coordinates. -/
theorem rotor_split (h3 : 3 ≤ N.val) (h4 : N.val ≤ 4) (hik : i ≠ k) :
    ∃ (j : Fin N) (D : Split {i,k} i j), D.P = rotors ∧
      ∀ s, (D.coord s).1 = (s.val i, s.val k) := by
  have hN : N = 3 ∨ N = 4 := by
    rcases (show N.val = 3 ∨ N.val = 4 by omega) with h | h
    · exact .inl (PNat.eq h)
    · exact .inr (PNat.eq h)
  rcases hN with rfl | rfl
  · obtain ⟨π, h1, h2⟩ : ∃ π : Equiv.Perm (Fin (3 : ℕ+)), π 1 = i ∧ π 2 = k := by
      revert i k
      decide
    subst h1 h2
    have hd : ({0} : Finset (Fin (3 : ℕ+)))ᶜ.map π.toEmbedding = {π 1, π 2} := by
      rw [show ({0} : Finset (Fin (3 : ℕ+)))ᶜ = {1,2} by decide]
      simp only [Finset.map_insert, Finset.map_singleton, Equiv.coe_toEmbedding]
    rw [← hd]
    refine ⟨_, Stiffness.Slab.permute (FixedCenter.swap splitThree) π, rfl, fun s => ?_⟩
    rw [← Stiffness.Slab.relabel_apply π s 1, ← Stiffness.Slab.relabel_apply π s 2]
    rfl
  · obtain ⟨π, h1, h2⟩ : ∃ π : Equiv.Perm (Fin (4 : ℕ+)), π 0 = i ∧ π 2 = k := by
      revert i k
      decide
    subst h1 h2
    have hd : ({0,2} : Finset (Fin (4 : ℕ+))).map π.toEmbedding = {π 0, π 2} := by
      simp only [Finset.map_insert, Finset.map_singleton, Equiv.coe_toEmbedding]
    rw [← hd]
    refine ⟨_, Stiffness.Slab.permute splitFour π, rfl, fun s => ?_⟩
    rw [← Stiffness.Slab.relabel_apply π s 0, ← Stiffness.Slab.relabel_apply π s 2]
    rfl

/-- The difference of coordinate products in the first block. -/
def same (a b : V) (z : V → Coords) : ℝ :=
  (z a).1.1 * (z b).1.1 - (z a).1.2 * (z b).1.2

theorem continuous_same (a b : V) : Continuous (same a b) := by
  unfold same
  fun_prop

theorem same_sample (Q : Sector) (t : V → I) (z : V → Circle) (w : V → Q.Ω) (a b : V) :
    same a b (sample rotors Q t z w) =
      (radius t a * radius t b) * XY.realTest (XY.evaluation a * XY.evaluation b) 1 z := by
  have he : XY.realTest (XY.evaluation a * XY.evaluation b) 1 z =
      ((z a : ℂ) * (z b : ℂ)).re := by
    simp only [XY.realTest, ContinuousMap.coe_mk, mul_one]
    exact congrArg Complex.re (Circle.coe_mul _ _)
  rw [he, Complex.mul_re]
  simp only [same, sample, assemble, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  change radius t a * (z a : ℂ).re * (radius t b * (z b : ℂ).re) -
    radius t a * (z a : ℂ).im * (radius t b * (z b : ℂ).im) = _
  ring

variable [Fintype V] [Fintype E] (S : QuantumFieldTheory.SpinField.OrderedPhase.Radial.Graph V E) (Q : Sector)

theorem conditional_same (a b : V) (t : V → I) :
    S.conditional rotors Q (same a b) t =
      radius t a * radius t b * rotorMean S.x S.y S.J S.h (XY.evaluation a * XY.evaluation b) t := by
  rw [S.conditional_first rotors Q t (fun z w => same_sample Q t z w a b)]
  refine (Graph.average_scale rotors S.x S.y t _ (XY.realTest (XY.evaluation a * XY.evaluation b) 1)).trans ?_
  exact congrArg (_ * ·) (congrFun (rotor_average_real S.x S.y _) t)

theorem monotone_same (a b : V) : Monotone (S.conditional rotors Q (same a b)) := by
  simp only [funext (conditional_same S Q a b)]
  exact monotone_word a b (monotone_rotorMean S.x S.y S.hJ S.hh _)
    (rotorMean_mem S.x S.y S.hJ S.hh _)

theorem monotone_right (P : Sector) (x y : V) :
    Monotone (S.conditional P Q fun z => -right x y z) := by
  have hg := Q.good S.x S.y S.hK S.hg
  have hw : Word Q.dir (edge Q.dir x y) := .edge x y
  have he (t : V → I) : S.conditional P Q (fun z => -right x y z) t =
      -(radius (otherBlock t) x * radius (otherBlock t) y *
        average Q.μ Q.dir S.x S.y S.K S.g (edge Q.dir x y) (otherBlock t)) := by
    rw [S.conditional_right P Q t (r := 0)
      (t := -(radius (otherBlock t) x * radius (otherBlock t) y)) hw
      (fun a b => by rw [zero_add, right_sample, neg_mul]), zero_add, neg_mul]
  intro t t' ht
  rw [he, he]
  exact neg_le_neg (monotone_word x y (hg.mono hw) (hg.mem hw) (antitone_otherBlock ht))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Mark
end
