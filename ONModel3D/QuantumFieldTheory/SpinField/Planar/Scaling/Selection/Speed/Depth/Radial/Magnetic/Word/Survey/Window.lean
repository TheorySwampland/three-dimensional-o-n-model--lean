module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Seed.Stencil

/-! A fixed separated configuration needs a window of radius at
most a constant times the magnification, uniformly along the annular
stopping schedule. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open Reference Critical Finset Meet Filter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Return.Local
open Letter.Period.Magnetic.Short (snap)
open Seed (Stencil)
open scoped Classical Topology
variable {A : Type} [Fintype A] {m g k H q : ℕ} {K : Channel (width m) A}
local notation "b" => (width m:ℝ)

theorem fits {p : ℝ} (hp : 0 < p) (hb : 1 < b) (g k : ℕ) :
    ∀ᶠ j in atTop, width m * (g*thickness k j) ≤ ⌊b^j*p⌋₊ := by
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one k
    (inv_nonneg.mpr (zero_lt_one.trans hb).le) (inv_lt_one_of_one_lt₀ hb)).const_mul (b*g)
  rw [mul_zero] at h
  filter_upwards [eventually_ge_atTop 1,h.eventually (gt_mem_nhds hp)] with j hj hj'
  refine Nat.le_floor ?_
  rw [thickness,max_eq_right hj,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,mul_comm (b^j),
    ← div_le_iff₀ (pow_pos (zero_lt_one.trans hb) j),div_eq_mul_inv,← inv_pow]
  exact (le_of_eq (by ring : b * (g * (j:ℝ)^k) * b⁻¹ ^ j =
    b * g * ((j:ℝ)^k * b⁻¹ ^ j))).trans hj'.le

open StatisticalMechanics in
private theorem axis_norm (d : ℕ) : ‖axis d‖ ≤ (d:ℝ) := by
  refine mem_box_norm.mp ?_
  rw [PhaseDiagram.Pressure.box_mem_iff]
  intro i
  by_cases hi : i = 0
  · subst i
    simp [axis]
  simp [axis,Pi.single_eq_of_ne hi]

theorem support_width (hc : Mixing.Interior K) (hb : 1 < width m) (hg : 0 < g)
    (hh : 0 < H) {a : Signal.Mark} (hd : width m * (g*H) ≤ a.2.1)
    {x : Site} (hx : x ∈ support K (shell m g H) a) :
    ‖x‖ ≤ ‖a.1‖ + 2 * a.2.1 := by
  simp only [support,mem_insert] at hx
  rcases hx with rfl | rfl | rfl | hx
  · rw [norm_zero]; positivity
  · linarith only [axis_norm a.2.1,norm_nonneg a.1,Nat.cast_nonneg (α := ℝ) a.2.1]
  · exact le_add_of_nonneg_right (by positivity)
  have h := input_distance hc hg hh hd hx hb
  have h₀ : ‖x-a.1‖ ≤ 2 * a.2.1 :=
    (le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast hg : (1:ℝ) ≤ g)).trans h
  rw [add_comm]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add h₀ le_rfl)

theorem window (hc : Mixing.Interior K) (hb : 1 < b) (hg : 0 < g) (k : ℕ) (D : Stencil q)
    (hi : Function.Injective D.x) :
    ∃ C : ℕ, ∀ᶠ j in atTop,
      sites K (shell m g (thickness k j)) (D.order m j) ⊆ box (C*width m^j) := by
  obtain ⟨n,L,hL⟩ := Letter.Period.Magnetic.Short.depth hb hi
  let P := ∑ i, (D.d i).val
  have hp (i) : (D.d i).val ≤ P :=
    single_le_sum (f := fun i => (D.d i).val) (fun i _ => (D.d i).property.le) (mem_univ i)
  obtain ⟨C,hC⟩ := exists_nat_gt (|L| + 2 * P)
  have hs : ∀ᶠ j in atTop, ∀ i, width m * (g*thickness k j) ≤ ⌊b^j*(D.d i).val⌋₊ :=
    eventually_all.mpr fun i => fits (D.d i).property hb g k
  refine ⟨C,?_⟩
  filter_upwards [hs,hL] with j hj hj'
  intro x hx
  obtain ⟨i,_,hx⟩ := mem_biUnion.mp hx
  have hmem := List.get_mem (D.order m j) i
  obtain ⟨u,hu⟩ := List.mem_ofFn.mp hmem
  rw [← hu] at hx
  have hs := support_width hc (by exact_mod_cast hb) hg
    (pow_pos (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 j)) k) (a :=
    (Smooth.sites (snap m j D.x) u,⌊b^j*(D.d u).val⌋₊,D.c u)) (hj u) hx
  have h₁ : ‖Smooth.sites (snap m j D.x) u‖ ≤ |L| * b^j := (hj'.1 u).trans
    (mul_le_mul (le_abs_self _) (pow_le_pow_right₀ hb.le (Nat.sub_le j n))
      (by positivity) (abs_nonneg _))
  have h₂ : (⌊b^j*(D.d u).val⌋₊:ℝ) ≤ b^j * P :=
    (Nat.floor_le (mul_nonneg (by positivity) (D.d u).property.le)).trans
      (mul_le_mul_of_nonneg_left (hp u) (by positivity))
  refine mem_box_norm.mpr (hs.trans ?_)
  rw [Nat.cast_mul,Nat.cast_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hC.le (by positivity))
  dsimp only
  linarith only [h₁,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
