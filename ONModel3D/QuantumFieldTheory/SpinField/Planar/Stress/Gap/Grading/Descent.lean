module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Grading.Spin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Grading.Degree
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Grading.Shift
import Mathlib.Tactic.Linarith

/-!
# Lowering by the degree filtration

A nonzero dilation eigenvector either is primary or descends one
level while its energy drops by one. The degree has a lower bound,
so this process terminates without a spectral assumption.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Grading

namespace Action

variable {W : Type*} [AddCommGroup W] [Module ℝ W]
    {A : Action W} {B : Form W} {d p : ℝ} {x y : W}

/-- These are the only filtration hypotheses needed for descent. -/
structure Levels (A : Action W) (V : ℝ → Submodule ℝ W) : Prop where
  below : ∀ p, p < 0 → V p = ⊥
  lower : ∀ i p x, x ∈ V p → A.K i x ∈ V (p-1)

variable {V : ℝ → Submodule ℝ W}

theorem Levels.lower_pow (hv : A.Levels V) (hx : x ∈ V p) (i : Fin 3) (n : ℕ) :
    ((A.K i)^n) x ∈ V (p-n) := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,Nat.cast_succ,← sub_sub]
    exact hv.lower _ _ _ ih

theorem Levels.nil (hv : A.Levels V) (he : ∀ y, ∃ p, y ∈ V p) (i : Fin 3) :
    Shift.Nil (A.K i) := by
  intro y
  obtain ⟨p,hp⟩ := he y
  obtain ⟨n,hn⟩ := exists_nat_gt p
  have hu := hv.lower_pow hp i n
  rw [hv.below _ (sub_neg.mpr hn),Submodule.mem_bot] at hu
  exact ⟨n,hu⟩

theorem Levels.descend (hv : A.Levels V) (h : A.Law) (hx : x ≠ 0)
    (hp : x ∈ V p) (hd : A.D x = d • x) :
    ∃ (n : ℕ) (y : W), y ≠ 0 ∧ y ∈ V (p-n) ∧ A.Primary (d-n) y := by
  obtain ⟨n,hn⟩ := exists_nat_gt p
  induction n generalizing x d p with
  | zero =>
    rw [Nat.cast_zero] at hn
    rw [hv.below p hn,Submodule.mem_bot] at hp
    exact (hx hp).elim
  | succ n ih =>
    by_cases hk : ∀ i, A.K i x = 0
    · exact ⟨0,x,hx,by simpa using hp,by simpa using (show A.Primary d x from ⟨hd,hk⟩)⟩
    push Not at hk
    obtain ⟨i,hi⟩ := hk
    have he : A.D (A.K i x) = (d-1) • A.K i x := by
      rw [h.dk,hd,map_smul,sub_smul,one_smul]
    rw [Nat.cast_succ] at hn
    obtain ⟨k,y,hy,hv',h'⟩ := ih hi (hv.lower _ _ _ hp) he (by linarith)
    refine ⟨k+1,y,hy,?_,?_⟩
    · rw [Nat.cast_succ,add_comm (k:ℝ),← sub_sub]
      exact hv'
    rw [Nat.cast_succ,add_comm (k:ℝ),← sub_sub]
    exact h'

theorem Radial.primary_floor (hb : A.Radial B) (h : A.Law) (hp : A.Primary d x)
    (hx : x ≠ 0) : d = 0 ∨ 1/2 ≤ d := by
  by_cases hd : d = 0
  · exact Or.inl hd
  by_cases hs : A.Scalar x
  · exact Or.inr (hb.scalar_bound h hp hx hs hd)
  unfold Scalar at hs
  push Not at hs
  have hu : 1 ≤ d := hb.coupling_bound (v := fun i => A.T i x) h (hp.axis h)
    (fun i => by rw [h.coupling_axis,one_smul]) hs
  exact Or.inr (by linarith)

theorem Radial.energy_floor (hb : A.Radial B) (h : A.Law) (hv : A.Levels V)
    (hx : x ≠ 0) (hp : x ∈ V p) (hd : A.D x = d • x) : d = 0 ∨ 1/2 ≤ d := by
  obtain ⟨n,y,hy,_,h'⟩ := hv.descend h hx hp hd
  rcases hb.primary_floor h h' hy with hz|hz
  · by_cases hn : n = 0
    · left
      simpa [hn] using hz
    have hu : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    exact Or.inr (by linarith)
  exact Or.inr (by linarith [Nat.cast_nonneg (α := ℝ) n])

theorem Levels.energy_upper (hv : A.Levels V) (h : A.Law)
    (hu : ∀ (q e : ℝ) (y : W), y ∈ V q → A.Primary e y → y ≠ 0 → e ≤ q)
    (hx : x ≠ 0) (hp : x ∈ V p) (hd : A.D x = d • x) : d ≤ p := by
  obtain ⟨_,y,hy,hv',h'⟩ := hv.descend h hx hp hd
  exact (sub_le_sub_iff_right _).mp (hu _ _ y hv' h' hy)


end Action

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Grading
end
