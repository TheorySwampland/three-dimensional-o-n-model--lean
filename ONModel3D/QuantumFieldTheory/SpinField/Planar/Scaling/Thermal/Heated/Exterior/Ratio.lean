module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Patch

/-! Recover the raw ratio test from separated critical coefficients.
The pressure and the heating parameter use the original thermal unit.
The index of the second lattice runs through a further heated extraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior

open Critical Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation
open Anchor (band mesh unit tracks)
open Dose (OneArm Forest)
open Heat.Sign (cosine)
open Reheat.Reconstruction (ends)
open Reheat.Sparse (sample table observes)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {T : ℕ → ℝ}
    {u v : ℕ → ℕ} {k : ℕ} {t δ η : ℝ} {P Q R : FieldLaw 2}

def FixedOrder (ν : State) (S : LatticeFamily) (p : RealTest) (Q : FieldLaw 2) : Prop :=
  ∃ᶠ k : ℕ in atTop, ∀ X : Config 2 (k+k), Function.Injective X → (∀ j, ‖X j‖ < 1) →
    Jets ν S p (Unit.T ν) Q X

theorem cross {f g : Config 2 (k+k) → ℕ → ℝ} {z : Config 2 (k+k) → ℝ}
    {W : Set (Config 2 (k+k))} {r s : ℕ → ℝ}
    (hr : ∀ i, 0 < r i) (hs : ∀ i, 0 < s i) {j : ℕ → ℕ} (hj : StrictMono j)
    (hz : ∀ x ∈ W, 0 < z x)
    (hf : ∀ x ∈ W, Tendsto (fun i => r i * f x i) atTop (𝓝 (z x)))
    (hg : ∀ x ∈ W, Tendsto (fun i => s i * g x (j i)) atTop (𝓝 (z x))) :
    Reheat.Sparse.Relative W f g := by
  intro x hx y hy ε hε
  have h₀ : z x * z y < (1+ε) * (z y * z x) := by
    rw [mul_comm (z x)]
    exact lt_mul_of_one_lt_left (mul_pos (hz _ hy) (hz _ hx)) (lt_add_of_pos_right _ hε)
  have he := ((hf x hx).mul (hg y hy)).eventually_lt
    (((hf y hy).mul (hg x hx)).const_mul (1+ε)) h₀
  rw [Filter.Frequently]
  intro hn
  have hu : Tendsto (fun i => (i,j i)) atTop (atTop ×ˢ atTop) :=
    tendsto_id.prodMk hj.tendsto_atTop
  obtain ⟨i,hi,hi'⟩ := (he.and (hu.eventually hn)).exists
  apply hi'
  apply le_of_mul_le_mul_left _ (mul_pos (hr i) (hs i))
  convert hi.le using 1 <;> ring

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hb : Bond.Recovers ν hS p) (ha : OneArm ν)
    (hf : ∀ᶠ M in atTop, Forest ν (Unit.T ν) M) (ht : 0 < t)
    (h : HeatedLimit ν S p (Unit.T ν) t u Q P)

include hν hS hp hb ha hf ht h

theorem FixedOrder.ratios (ho : FixedOrder ν S p Q) : Calibration.Ratios h := by
  intro v hv hvp hc
  have hT := hb.tendsto_T hν hp
  obtain ⟨j,R,hj,h'⟩ := joint_subseq hν hS hp hT ht hv hvp hc
  obtain ⟨_,hP⟩ := Calibration.info hν hS hp hb ha hf ht h
  refine (ho.and_eventually (eventually_ge_atTop 1)).mono fun m hm => ?_
  obtain ⟨W,hw,hw'⟩ := positive_patch hν hS hp hT ht.le h hP hm.2
  obtain ⟨hr,he⟩ := observes (band (Unit.T ν) t u) (mesh u h.pos) (unit ν S p u h.pos) m
  obtain ⟨hs,he'⟩ := observes (band (Unit.T ν) t (v ∘ j)) (mesh _ h'.pos)
    (unit ν S p _ h'.pos) m
  refine ⟨W,hw,cross hr hs hj (z := cosine P (ends m)) (fun x hx => (hw' x hx).2) ?_ ?_⟩
  · intro x hx
    have hl := (tracks hS hT ht.le h hν hp).limit (ends m) (hw.1 x hx)
    rw [Anchor.cosine P _ (hw.1 x hx)] at hl
    exact hl.congr fun i => he i x
  intro x hx
  have hl := (tracks hS hT ht.le h' hν hp).limit (ends m) (hw.1 x hx)
  rw [Anchor.cosine R _ (hw.1 x hx),
    ← (hm.1 x (hw.1 x hx) (hw' x hx).1).same hν hS hp hb ht h h' (hw.1 x hx) ha
      (hw' x hx).1] at hl
  exact hl.congr fun i => he' i x

theorem FixedOrder.consistent (hg : Equator.Rigid.Growth ν η)
    (ho : FixedOrder ν S p Q) (hs : Reheat.Strict (Reheat.profile P) δ) :
    Heat.Consistent ν S p Q :=
  (ho.ratios hν hS hp hb ha hf ht h).consistent hν hS hp hg hb ha hf ht h hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior
end
