module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.EstimateState
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Growth

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Geometry
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial


/-! A common finite family may contain point words of arbitrary lengths.
It is the algebraic domain for the radial estimates. -/

variable {ι : Type} [Fintype ι] {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

def combine (a : ι → Word) (c : ι → ℝ) (f : Word → H) : H :=
  ∑ k, c k • f (a k)

section
variable (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ)

def Word.D (x : Word) : Space G Δ := Radial.D G Δ x.label x.point
def Word.P (i : Fin 3) (x : Word) : Space G Δ := Radial.P G Δ x.label x.point i
def Word.K (i : Fin 3) (x : Word) : Space G Δ := Radial.K G Δ x.label x.point i
def Word.M (i j : Fin 3) (x : Word) : Space G Δ := Radial.M G Δ x.label x.point i j

def orbit (t : ℝ) (x : Word) : Space G Δ := scaled G Δ x.label x.point t

theorem vector_eq_state (x : Word) : vector G Δ x = state G Δ x.label x.point := by
  rw [state, dite_eq_left x.good]
  rfl

@[simp] theorem orbit_one : orbit G Δ 1 = vector G Δ := by
  funext x
  rw [orbit, scaled_one, vector_eq_state]

end

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ s t : ℝ}

theorem orbit_inner (hc : G.IsConformal (fun _ => Δ)) (x y : Word)
    (ht : 0 < t) (ht' : t ≤ 1) (hs : 0 < s) (hs' : s ≤ 1) :
    ⟪orbit G Δ t x, orbit G Δ s y⟫_ℝ =
      ⟪vector G Δ x, orbit G Δ (t*s) y⟫_ℝ := by

  have hxt := x.good.shrink ht ht'
  have hys := y.good.shrink hs hs'
  have hyts := y.good.shrink (mul_pos ht hs) ((mul_le_of_le_one_right ht.le hs').trans ht')
  let p := Fin.append (inversion ∘ (t • x.point)) (s • y.point)
  have hi : Function.Injective p := (hxt.word x.label).joint_distinct (hys.word y.label)
  have hd := dilate_spin hc (Fin.append x.label y.label) hi 0 ht
  have hp : (fun i => t • (1:Tensor).mulVec (p i) + 0) =
      Fin.append (inversion ∘ x.point) ((t*s) • y.point) := by
    funext i
    cases i using Fin.addCases with
    | left i => simp [p, inv_scale ht, smul_inv_smul₀ ht.ne']
    | right i => simp [p, smul_smul]
  have ha : t ^ (-((x.length+y.length:ℕ):ℝ) * Δ) =
      (energy Δ x.length t * energy Δ y.length t)⁻¹ := by
    rw [energy_eq Δ _ ht, energy_eq Δ _ ht, ← Real.rpow_add ht, ← Real.rpow_neg ht.le]
    congr 1
    push_cast
    ring
  rw [hp, ha] at hd
  have hl : ⟪state G Δ x.label (t • x.point), state G Δ y.label (s • y.point)⟫_ℝ =
      (size Δ (t • x.point))⁻¹ *
      spin G (x.length+y.length) (Fin.append x.label y.label) p :=
    inner_state hc x.label hxt y.label hys
  have hr : ⟪state G Δ x.label x.point, state G Δ y.label ((t*s) • y.point)⟫_ℝ =
      (size Δ x.point)⁻¹ * spin G _ (Fin.append x.label y.label)
        (Fin.append (inversion ∘ x.point) ((t*s) • y.point)) :=
    inner_state hc x.label x.good y.label hyts

  rw [orbit,orbit,orbit,scaled,scaled,scaled,vector_eq_state,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, hl, hr, hd,
    size_scale Δ ht, energy_mul Δ _ ht hs]
  have h₁ := (energy_pos Δ x.length ht).ne'
  have h₂ := (energy_pos Δ y.length ht).ne'
  have h₃ := (size_pos Δ x.good).ne'
  field_simp

variable {κ : Type} [Fintype κ]

theorem inner_combine (a : ι → Word) (c : ι → ℝ) (b : κ → Word) (d : κ → ℝ)
    (u v : Word → Space G Δ) :
    ⟪combine a c u, combine b d v⟫_ℝ = ∑ i, ∑ j, c i * d j * ⟪u (a i), v (b j)⟫_ℝ := by
  rw [combine, combine, sum_inner]
  simp only [inner_sum, real_inner_smul_left, real_inner_smul_right, mul_assoc, mul_left_comm]

theorem combine_inner (hc : G.IsConformal (fun _ => Δ))
    (a : ι → Word) (c : ι → ℝ) (b : κ → Word) (d : κ → ℝ)
    (ht : 0 < t) (ht' : t ≤ 1) (hs : 0 < s) (hs' : s ≤ 1) :
    ⟪combine a c (orbit G Δ t), combine b d (orbit G Δ s)⟫_ℝ =
      ⟪combine a c (vector G Δ), combine b d (orbit G Δ (t*s))⟫_ℝ := by
  rw [inner_combine, inner_combine]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
    rw [orbit_inner hc _ _ ht ht' hs hs']

end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
