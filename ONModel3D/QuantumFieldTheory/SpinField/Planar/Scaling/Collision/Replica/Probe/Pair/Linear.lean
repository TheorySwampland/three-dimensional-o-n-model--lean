module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe.Expansion.Basic

/-! Keep the coefficient of the double direct pairing in both positive
terms. It cancels against the lower bounds on the same-layer dipoles and
the constant term in the physical cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe.Pair

open NonGaussian.Bridge

variable {I E : Type} [Fintype I] [Fintype E] (g : Graph I E)
  (v : I → ℝ) (P N : List (Bool × I))

def dipole (x y : Bool × I) : ℝ :=
  insert g v P N (fun s => word (spin s) [x] [y])

def common (i j : I) : ℝ :=
  insert g v P N (fun s => word (spin s) [(true,i),(false,i)] [(true,j),(false,j)])

def overlapPair (i j : I) : ℝ :=
  insert g v P N (fun s => single i s * single j s)

theorem expand (G : ℝ) (i j : I) :
    insert g v P N (Response.physicalPair G i j) =
      overlapPair g v P N i j + common g v P N i j / 2 -
        2 * G * ((dipole g v P N (true,i) (true,j) + dipole g v P N (false,i) (false,j) -
          dipole g v P N (true,i) (false,j) - dipole g v P N (false,i) (true,j)) / 2) +
        G ^ 2 * physical g v P N := by
  let D (c d : Bool) (s : Sample I) := word (spin s) [(c,i)] [(d,j)]
  let A (s : Sample I) := single i s * single j s
  let B (s : Sample I) := word (spin s) [(true,i),(false,i)] [(true,j),(false,j)]
  let T (s : Sample I) := D true true s + D false false s - D true false s - D false true s
  have hD (c d : Bool) : Continuous (D c d) := continuous_word continuous_spin _ _
  have hA : Continuous A := (continuous_single i).mul (continuous_single j)
  have hB : Continuous B := continuous_word continuous_spin _ _
  have h₁ : Continuous (fun s => D true true s + D false false s) :=
    (hD _ _).add (hD _ _)
  have h₂ : Continuous (fun s => D true true s + D false false s - D true false s) :=
    h₁.sub (hD _ _)
  have hT : Continuous T := h₂.sub (hD _ _)
  have h₃ : Continuous (fun s => A s + B s / 2) := hA.add (hB.div_const _)
  have h₄ : Continuous (fun s => 2 * G * (T s / 2)) := continuous_const.mul (hT.div_const _)
  have h₅ : Continuous (fun s => A s + B s / 2 - 2 * G * (T s / 2)) := h₃.sub h₄
  change insert g v P N (fun s => A s + B s / 2 - 2 * G * (T s / 2) + G ^ 2) = _
  rw [insert_add g v P N h₅ continuous_const, insert_const, insert_one, insert_sub g v P N h₃ h₄,
    insert_add g v P N hA (show Continuous (fun s => B s / 2) from hB.div_const _),
    insert_div, insert_const_mul, insert_div]
  unfold T
  rw [insert_sub g v P N h₂ (hD false true), insert_sub g v P N h₁ (hD true false),
    insert_add g v P N (hD true true) (hD false false)]
  rfl

theorem cancel {G r M D X Y A B U V : ℝ} (hG : 0 ≤ G) (hD : 0 ≤ D)
    (hX : X ≤ G ^ 2 * M / 2 + D * (G + r ^ 2) * r ^ 2)
    (hY : Y ≤ G ^ 2 * M + D * (G + r ^ 2) * r ^ 2)
    (hA : G * M ≤ A) (hB : G * M ≤ B) (hU : U ≤ D * r ^ 2) (hV : V ≤ D * r ^ 2) :
    X + Y / 2 - 2 * G * ((A + B - U - V) / 2) + G ^ 2 * M ≤
      4 * D * (G + r ^ 2) * r ^ 2 := by
  have h : 2 * (G * M - D * r ^ 2) ≤ A + B - U - V := by linarith only [hA,hB,hU,hV]
  linarith only [hX, hY, mul_le_mul_of_nonneg_left h hG,
    mul_nonneg (mul_nonneg hD hG) (sq_nonneg r),
    mul_nonneg hD (show 0 ≤ r ^ 4 by positivity)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe.Pair
end
