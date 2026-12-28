module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Ward.Identity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Overlap.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Overlap.Spins

/-!
# The box identity for normalized readings

The averaged normal bond appears on both normal faces. After division by the
square of the mirror norm the identity relates one word of two spins to words
of one bond and two spins on the faces of the box.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Ward

open Critical NonGaussian Scaling MeasureTheory Filter
open Critical.Interaction hiding radius
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Response (mesh mesh_val)
open Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Fold (leg)
open Stress.Fixed.Gap.Screen.Flow (atom atom_shift)
open QFTInfra.LatticeMaximalCorrelation (shift axisReflection)
open Lattice.Bound (Base base)
open Overlap (head slot_shift)
open Finset (Icc)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing} {a b L l : ℕ}
  {r h : ℕ → ℕ} {x x' : Site}

/-- One bond at a site and the two spins. -/
def face (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing) (a b : ℕ)
    (r h : ℕ → ℕ) (x x' : Site) (j : ℕ) (i : Fin 3) (y : Site) : ℝ :=
  ratio ν a b r h (fun _ => head z (r j) ![.inr i, .inl 0, .inl 0] ![y, x, x']) j

theorem slot_bonds {n : ℕ} (hn : 0 < n) (z : Spacing → Spacing) (i : Fin 3) (s t u : ℤ)
    (σ : SpinConfiguration 2) : shift (site (s, t, u)) (slot z n (.inr i)) σ =
      (n : ℝ) ^ 2 * if i = 0 then 1 / 2 * (Current.bond betaChi 0 (site (s, t, u)) σ +
        Current.bond betaChi 0 (site (s - 1, t, u)) σ) else
          Current.bond betaChi i (site (s, t, u)) σ := by
  have hm : (mesh n).val⁻¹ = n := by rw [mesh_val hn, inv_inv]
  have ha (i : Fin 3) (y : Site) : atom i (fun v => σ (y + v)) = Current.bond betaChi i y σ :=
    congrFun (atom_shift i y) σ
  have hy : site (s, t, u) + -Pi.single 0 1 = site (s - 1, t, u) := by
    funext k
    fin_cases k <;> simp [site, sub_eq_add_neg]
  rw [slot_bond]
  split
  next hi =>
    change 1 / 2 * ((mesh n).val⁻¹ ^ 2 * atom 0 (fun v => σ (site (s, t, u) + v)) +
      (mesh n).val⁻¹ ^ 2 * atom 0 fun v => σ (site (s, t, u) + (-Pi.single 0 1 + v))) = _
    simp only [← add_assoc]
    rw [ha, ha, hy, hm]
    ring
  next hi =>
    change (mesh n).val⁻¹ ^ 2 * atom i (fun v => σ (site (s, t, u) + v)) = _
    rw [ha, hm]

theorem head_three (z : Spacing → Spacing) (n : ℕ) (i : Fin 3) (y : Site) :
    head z n ![.inr i, .inl 0, .inl 0] ![y, x, x'] =
      shift y (slot z n (.inr i)) * ((z (mesh n)).val ^ 2 • (leg 0 x * leg 0 x')) := by
  unfold head
  rw [Fin.prod_univ_three]
  change shift y (slot z n (.inr i)) * shift x (slot z n (.inl 0)) *
    shift x' (slot z n (.inl 0)) = _
  rw [slot_shift, slot_shift, mul_assoc, smul_mul_smul_comm, ← sq]

theorem head_varied (z : Spacing → Spacing) (n : ℕ) :
    head z n ![.inl 0, .inl 1] ![x', x] = (z (mesh n)).val ^ 2 • (leg 1 x * leg 0 x') := by
  rw [Overlap.spin_head]
  change _ • (leg 0 x' * leg 1 x) = _
  rw [mul_comm]

/-- The face words in terms of the bond words of the exact identity. -/
theorem face_word {j : ℕ} (hr : 0 < r j) (i : Fin 3) (s t u : ℤ) :
    let J := bondWord ν x x' (far ν a b (r j) (h j))
    face ν z a b r h x x' j i (site (s, t, u)) =
      (r j : ℝ) ^ 2 * (z (mesh (r j))).val ^ 2 / amount ν a b (r j) (h j) ^ 2 *
        if i = 0 then 1 / 2 * (J 0 s t u + J 0 (s - 1) t u) else J i s t u := by
  intro J
  let P : Observable := leg 0 x * leg 0 x' * far ν a b (r j) (h j)
  have hP : IsBoundedObservable P :=
    ((coordinate_bounded x 0).mul (coordinate_bounded x' 0)).mul (far_bounded ν a b (r j) (h j))
  have hi (i : Fin 3) (y : Site) : Integrable (fun σ => Current.bond betaChi i y σ * P σ)
      ν.toMeasure := ((IsBoundedObservable.of_continuous (bond_continuous i y)).mul hP).integrable ν
  have hh : (∫ σ, head z (r j) ![.inr i, .inl 0, .inl 0] ![site (s, t, u), x, x'] σ *
      far ν a b (r j) (h j) σ ∂ν.toMeasure) = (r j : ℝ) ^ 2 * (z (mesh (r j))).val ^ 2 *
        if i = 0 then 1 / 2 * (J 0 s t u + J 0 (s - 1) t u) else J i s t u := by
    have hp (σ : SpinConfiguration 2) :
        head z (r j) ![.inr i, .inl 0, .inl 0] ![site (s, t, u), x, x'] σ *
          far ν a b (r j) (h j) σ = (r j : ℝ) ^ 2 * (z (mesh (r j))).val ^ 2 *
            ((if i = 0 then 1 / 2 * (Current.bond betaChi 0 (site (s, t, u)) σ +
              Current.bond betaChi 0 (site (s - 1, t, u)) σ) else
                Current.bond betaChi i (site (s, t, u)) σ) * P σ) := by
      rw [head_three, Pi.mul_apply, slot_bonds hr]
      simp only [P, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
      ring
    simp only [hp]
    rw [integral_const_mul]
    refine congrArg _ ?_
    split
    · have he (σ : SpinConfiguration 2) : 1 / 2 * (Current.bond betaChi 0 (site (s, t, u)) σ +
          Current.bond betaChi 0 (site (s - 1, t, u)) σ) * P σ =
          1 / 2 * (Current.bond betaChi 0 (site (s, t, u)) σ * P σ +
            Current.bond betaChi 0 (site (s - 1, t, u)) σ * P σ) := by ring
      simp only [he]
      rw [integral_const_mul, integral_add (hi 0 _) (hi 0 _)]
      rfl
    · rfl
  unfold face ratio
  rw [hh]
  ring

/-- The normalized identity. -/
theorem ratio_ward (hν : IsFreeBoundaryState betaChi ν) {j : ℕ} (hr : 0 < r j) (hL : 2 ≤ L)
    (hc : Continuous (far ν a b (r j) (h j))) (hx : angle L l x = 1) (hx' : angle L l x' = 0)
    (hd : DependsOn (far ν a b (r j) (h j)) {u | angle L l u = 0}) :
    let V := face ν z a b r h x x' j
    (r j : ℝ) ^ 2 * ratio ν a b r h (fun _ => head z (r j) ![.inl 0, .inl 1] ![x', x]) j =
      ∑ t ∈ Icc (-(l : ℤ)) l, ∑ u ∈ Icc (-(l : ℤ)) l,
        (V 0 (site (L, t, u)) - V 0 (site (0, t, u))) +
      ∑ s ∈ Icc (0 : ℤ) L, ramp L s * (∑ u ∈ Icc (-(l : ℤ)) l,
        (V 1 (site (s, l, u)) - V 1 (site (s, -(l : ℤ) - 1, u)))) +
      ∑ s ∈ Icc (0 : ℤ) L, ramp L s * (∑ t ∈ Icc (-(l : ℤ)) l,
        (V 2 (site (s, t, l)) - V 2 (site (s, t, -(l : ℤ) - 1)))) := by
  intro V
  have hw := box_ward hν hL hc hx hx' hd
  let c := (r j : ℝ) ^ 2 * (z (mesh (r j))).val ^ 2 / amount ν a b (r j) (h j) ^ 2
  have hl : (r j : ℝ) ^ 2 * ratio ν a b r h
      (fun _ => head z (r j) ![.inl 0, .inl 1] ![x', x]) j =
        c * ∫ σ, (leg 1 x * leg 0 x' * far ν a b (r j) (h j)) σ ∂ν.toMeasure := by
    unfold ratio
    have hp (σ : SpinConfiguration 2) : head z (r j) ![.inl 0, .inl 1] ![x', x] σ *
        far ν a b (r j) (h j) σ = (z (mesh (r j))).val ^ 2 *
          (leg 1 x * leg 0 x' * far ν a b (r j) (h j)) σ := by
      rw [head_varied]
      simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
      ring
    simp only [hp]
    rw [integral_const_mul]
    simp only [c]
    ring
  rw [hl, hw]
  have h₀ (s t u : ℤ) := face_word (ν := ν) (z := z) (a := a) (b := b) (h := h) (x := x)
    (x' := x') hr 0 s t u
  have h₁ (s t u : ℤ) := face_word (ν := ν) (z := z) (a := a) (b := b) (h := h) (x := x)
    (x' := x') hr 1 s t u
  have h₂ (s t u : ℤ) := face_word (ν := ν) (z := z) (a := a) (b := b) (h := h) (x := x)
    (x' := x') hr 2 s t u
  simp only [ite_true, ite_eq_right (by decide : (1 : Fin 3) ≠ 0),
    ite_eq_right (by decide : (2 : Fin 3) ≠ 0)] at h₀ h₁ h₂
  simp only [V, h₀, h₁, h₂, zero_sub, mul_add, Finset.mul_sum, mul_sub, mul_left_comm (ramp L _)]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Ward
end
