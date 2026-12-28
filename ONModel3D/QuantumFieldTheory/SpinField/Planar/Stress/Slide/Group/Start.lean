module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slide.Group.Layout

/-!
# The starting configuration

An arm reaches past its own signed face. All transverse coordinates
remain within one lattice step of the central cube. Taking one sixteenth
of the axial excess gives a common margin for every motion.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell.Slide.Group

open Filter MeasureTheory NonGaussian Construction.WallGate
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation (Normal)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open scoped Topology
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)

def depth (n M : ℕ) : ℕ := n / M / 16

def Band (n M : ℕ) (a : Arm) (x : Site) : Prop :=
  x ∈ box n ∧ (↑(n/2 + n/M) : ℤ) < coord a x ∧
    ∀ k ≠ a.1, |x k| ≤ (↑(n/2 + 1) : ℤ)

variable {n M : ℕ} {a b : Arm} {B : Arm → Block} {x : Site}

theorem Band.side (hx : Band n M a x) (hab : a ≠ b) :
    coord b x ≤ (↑(n/2 + 1) : ℤ) := by
  have hn := Nat.cast_nonneg (α := ℤ) (n/M)
  by_cases h : b.1 = a.1
  · rcases a with ⟨i,sa⟩
    rcases b with ⟨j,sb⟩
    change j = i at h
    subst j
    have hg := hx.2.1
    cases sa <;> cases sb <;> simp [coord] at hab hg ⊢ <;> omega
  · have hb := abs_le.mp (hx.2.2 _ h)
    unfold coord
    split <;> omega

theorem Band.far (hx : Band n M a x) :
    level n (depth n M) + 2 * depth n M ≤ coord a x := by
  have hg := hx.2.1
  unfold level depth
  have hn := Nat.cast_nonneg (α := ℤ) (n/M/16)
  omega

theorem start_layout (hn : 1 ≤ depth n M)
    (hB : ∀ a, ∀ x ∈ (B a).sites, Band n M a x) :
    Layout n (depth n M) transverse B := by
  let d := depth n M
  have hs : 16 * d ≤ n :=
    (Nat.mul_div_le (n / M) 16).trans (Nat.div_le_self n M)
  have hz : 1 ≤ d := hn
  have bound (a : Arm) (x : Site) (hx : x ∈ (B a).sites) (k : Fin 3) :
      |x k| ≤ (n : ℤ) := abs_le.mpr ((box_mem_iff _ _).mp (hB a x hx).1 k)
  have hnear (a b : Arm) (hb : b ≠ a) (x : Site) (hx : x ∈ (B b).sites) :
      coord a x ≤ level n d - 2*d := by
    have := (hB b x hx).side hb
    unfold level
    omega
  have hfar (a : Arm) (x : Site) (hx : x ∈ (B a).sites) :
      level n d + 2*d ≤ coord a x := (hB a x hx).far
  have hspace : Spaced n d B := by
    constructor
    · intro a x hx
      rw [box_mem_iff]
      intro k
      have := abs_le.mp (bound a x hx k)
      omega
    · intro a b hab x hx y hy
      have := hfar a x hx
      have := hnear a b hab.symm y hy
      apply coord_distance a
      omega
    · intro a x hx
      have hf := hfar a x hx
      apply coord_distance a
      rw [coord_zero]
      unfold level at hf
      omega
  refine ⟨⟨hn,hs⟩,hspace,fun a x hx j _ => bound a x hx j,fun a _ => hnear a,
    fun a _ => hfar a, fun x hx => ⟨bound _ _ hx _,hfar _ _ hx⟩,
    fun a _ x hx => bound a x hx _,?_⟩
  intro b hb hbot x hx
  have h₂ : b.1 = 2 := by simpa only [mem_transverse,not_not] using hb
  have he : b = ((2,true) : Arm) := by
    rcases b with ⟨j,_ | _⟩
    · exact (hbot (Prod.ext h₂ rfl)).elim
    · exact Prod.ext h₂ rfl
  subst b
  have hf := (hB _ x hx).2.1
  change (↑(n/2 + n/M) : ℤ) < x 2 at hf
  have hn := Nat.cast_nonneg (α := ℤ) (n/M)
  omega

theorem proportional {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) (hM : 0 < M) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, c * n j ≤ (depth (n j) M : ℝ) := by
  let P := M * 16
  have hp : 0 < P := by unfold P; positivity
  refine ⟨1 / (2 * P : ℝ),by positivity,?_⟩
  filter_upwards [hn.eventually_ge_atTop P] with j hj
  have ht := Nat.lt_mul_div_succ (n j) hp
  have h₁ : P ≤ P * (n j / P) := Nat.le_mul_of_pos_right _ (Nat.div_pos hj hp)
  have he : n j ≤ n j / P * (2*P) := by
    rw [Nat.mul_add,Nat.mul_one] at ht
    rw [show n j / P * (2*P) = 2 * (P * (n j / P)) by ring]
    omega
  rw [one_div,inv_mul_le_iff₀ (by positivity),mul_comm (2 * (P : ℝ)),
    depth,Nat.div_div_eq_div_mul]
  exact_mod_cast he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell.Slide.Group
end
