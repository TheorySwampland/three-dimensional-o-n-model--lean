module

public import ONModel3D.StatisticalMechanics.Cylinder.Diagonal.Ordinary
import Mathlib.Tactic

/-! A twice-long prism with an optional transverse identification at the last spatial bond. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Diagonal

open MeasureTheory PhaseDiagram
open scoped Matrix InnerProductSpace

variable {N L : ℕ+} {P : Type}

open FixedCenter.Large (prismMap)
open FixedCenter.Large.Fold (prismMap_zero prismMap_one prismMap_two)

abbrev Long (L : ℕ+) := ZMod (2 * L.val)
abbrev Box (L : ℕ+) := Periodic.T (2 * L.val) L
abbrev Plane (L : ℕ+) := Long L × ZMod L.val
abbrev Wide (P : Type) (L : ℕ+) := Plane L → P

def across (d : Long L) (u : Box L) : Box L :=
  (u.1 + (if u.2.1.val + 1 = L.val then d else 0), u.2.1 + 1, u.2.2)

def energy (d : Long L) (σ : Box L → Spin N) : ℝ :=
  ∑ u, (⟪(σ u).val, (σ (u+(1,0,0))).val⟫_ℝ +
    ⟪(σ u).val, (σ (across d u)).val⟫_ℝ + ⟪(σ u).val, (σ (u+(0,0,1))).val⟫_ℝ)

def sumBox [Fintype P] (β : ℝ) (x : P → Spin N) (w : P → ℝ) (d : Long L) : ℝ :=
  ∑ σ : Box L → P, (∏ u, w (σ u)^2) * Real.exp (β * energy d (x ∘ σ))

theorem across_zero (u : Box L) : across 0 u = u + (0,1,0) := by
  rcases u with ⟨t, x, y⟩
  simp [across]

theorem energy_zero (σ : Box L → Spin N) :
    energy 0 σ = torusEnergy (prismMap (2*L.val) L.val) σ := by
  simp only [energy, across_zero, torusEnergy, Fin.sum_univ_three, prismMap_zero, prismMap_one,
    prismMap_two]

theorem sumBox_zero [Fintype P] [DecidableEq P] (L : ℕ+) (β : ℝ)
    (x : P → Spin N) (w : P → ℝ) :
    sumBox (L := L) β x w 0 = (T L β x w ^ (2*L.val)).trace := by
  rw [trace_T]
  simp only [sumBox, energy_zero, partition, torusWeight]

def twist (P : Type) {L : ℕ+} (d : Long L) : Wide P L ≃ Wide P L :=
  Equiv.arrowCongr (Equiv.addRight (d, (0 : ZMod L.val))).symm (Equiv.refl P)

theorem twist_apply (d : Long L) (v : Wide P L) (z : Plane L) :
    twist P d v z = v (z + (d,0)) := rfl

def flat (x : P → Spin N) (v : Wide P L) : ℝ :=
  ∑ z, (⟪(x (v z)).val, (x (v (z + (1,0)))).val⟫_ℝ +
    ⟪(x (v z)).val, (x (v (z + (0,1)))).val⟫_ℝ)

def side (x : P → Spin N) (v v' : Wide P L) : ℝ :=
  ∑ z, ⟪(x (v z)).val, (x (v' z)).val⟫_ℝ

def wt (w : P → ℝ) (v : Wide P L) : ℝ := ∏ z, w (v z)

def W (L : ℕ+) (β : ℝ) (x : P → Spin N) (w : P → ℝ) :
    Matrix (Wide P L) (Wide P L) ℝ :=
  Matrix.of fun s t => (wt w s * wt w t) * Real.exp (β * ((flat x s + flat x t) / 2 + side x s t))

theorem W_transpose (L : ℕ+) (β : ℝ) (x : P → Spin N) (w : P → ℝ) :
    (W L β x w)ᵀ = W L β x w := by
  ext s t
  have he : side x t s = side x s t := Finset.sum_congr rfl fun _ _ => real_inner_comm _ _
  simp only [W, Matrix.transpose_apply, Matrix.of_apply, he, add_comm (flat x t),
    mul_comm (wt w t)]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Diagonal
end
