module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Grading.Descent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Grading.Second
import Mathlib.Tactic.Linarith

/-!
# Excluding negative powers in a one-magnet collision

A pole of order j has flux energy d+δ−j. The simple pole is a
spherical average, so it also intertwines rotations. This second fact
excludes the possible spinor pole in the open interval (1/2,1).
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free

open Grading

variable {W V : Type*} [AddCommGroup W] [Module ℝ W] [AddCommGroup V] [Module ℝ V]
    {A : Grading.Action W} {R : Grading.Action V} {B : Form V}
    {d δ : ℝ} {m j : ℕ} {w : W} {v : V}

/-- The two free endpoints, including the zero-energy scalar. -/
def Endpoint (m : ℕ) (d : ℝ) : Prop :=
  (m = 0 ∧ (d = 0 ∨ d = 1/2)) ∨ (m = 1 ∧ d = 1)

theorem Endpoint.energy (h : Endpoint m d) : d ≤ 1 := by
  rcases h with ⟨_,rfl|rfl⟩|⟨_,rfl⟩ <;> norm_num

theorem Endpoint.free {b : Form W} (he : Endpoint m d)
    (hb : A.Radial b) (h : A.Law) (hp : A.Primary d w) (hs : A.Spin m w) :
    A.laplace w = 0 := by
  rcases he with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl⟩
  · simp [Grading.Action.laplace,hb.zero_translation h hp]
  · exact hb.laplace_zero h hp (hb.scalar_of_spin_zero h hs)
  exact hb.spinor_laplace h hp hs

def Floor (R : Grading.Action V) : Prop :=
  ∀ (e : ℝ) (x : V), x ≠ 0 → R.D x = e • x → e = 0 ∨ 1/2 ≤ e

theorem floor_of_levels (hb : R.Radial B) (h : R.Law)
    {U : ℝ → Submodule ℝ V} (hu : R.Levels U) (hc : ∀ v, ∃ p, v ∈ U p) :
    Floor R := by
  intro e x hx hd
  obtain ⟨_,hp⟩ := hc x
  exact hb.energy_floor h hu hx hp hd

theorem Floor.negative (hf : Floor R) (hd : d < 0) (he : R.D v = d • v) : v = 0 := by
  by_contra hn
  rcases hf _ _ hn he with hp|hp <;> linarith

theorem Floor.primary (hf : Floor R) (h : R.Law) (hd : d < 1)
    (he : R.D v = d • v) : R.Primary d v := by
  refine ⟨he,fun i => hf.negative (sub_neg.mpr hd) ?_⟩
  rw [h.dk,he,map_smul,sub_smul,one_smul]

theorem Floor.no_pole (hf : Floor R) (hb : R.Radial B) (h : R.Law)
    (hδ : 1/2 < δ) (hδ' : δ < 1) (he : Endpoint m d)
    (hj : 1 ≤ j) (hd : R.D v = (d+δ-j) • v) (hs : j = 1 → R.Spin m v) :
    v = 0 := by
  rcases hj.eq_or_lt with heq|hj'
  · subst j
    rw [Nat.cast_one] at hd
    rcases he with ⟨_,rfl|rfl⟩|⟨rfl,rfl⟩
    · exact hf.negative (by linarith) hd
    · by_contra hn
      rcases hf _ _ hn hd with hp|hp <;> linarith
    by_contra hn
    exact (show 1+δ-1 < 1 by linarith).not_ge
      (hb.spinor_bound h (hf.primary h (by linarith) hd) hn (hs rfl))
  have hj'' : (2 : ℝ) ≤ j := by exact_mod_cast hj'
  exact hf.negative (by linarith [he.energy]) hd

theorem spin_image (C : W →ₗ[ℝ] V) (hs : A.Spin m w)
    (hc : ∀ i x, C (A.T i x) = R.T i (C x)) : R.Spin m (C w) := by
  have he := congrArg C hs
  unfold Grading.Action.Spin at *
  simpa only [Grading.Action.casimir,map_sum,map_neg,map_smul,hc] using he

theorem Floor.no_residue (hf : Floor R) (hb : R.Radial B) (h : R.Law)
    (hδ : 1/2 < δ) (hδ' : δ < 1) (he : Endpoint m d) (hs : A.Spin m w)
    (hj : 1 ≤ j) (C : W →ₗ[ℝ] V) (hd : R.D (C w) = (d+δ-j) • C w)
    (hc : j = 1 → ∀ i x, C (A.T i x) = R.T i (C x)) :
    C w = 0 :=
  hf.no_pole hb h hδ hδ' he hj hd fun hj' => spin_image C hs (hc hj')


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free
end
