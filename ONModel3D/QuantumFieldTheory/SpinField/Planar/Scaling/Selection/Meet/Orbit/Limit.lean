module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Hilbert
import Mathlib.Tactic.Linarith

/-! Predict a fine test from the entire next letter layer. The
finite-box predictors converge strongly in the actual L² space by
orthogonality and the finite conditional variance bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Reverse

open Reference Finset MeasureTheory Filter
open scoped Classical RealInnerProductSpace Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Tests A E} {p q : Letters A} {b : ℕ} {K : Channel b A}
    {S T : Finset Site} (Q : Sample B q) (L : Exhaustion)
    (hk : K.push q = p) (hp : ∀ S x, 0 < entries p S x)

/-- The actual finite predictor with values in the output letter law. -/
def stage (K : Channel b A) (p : Letters A) (S : Finset Site) : E →L[ℝ] Hilbert p :=
  box (D := Hilbert.tests p) Q K S

include hk hp

theorem stage_norm (S : Finset Site) (f : E) :
    ‖stage Q K p S f‖ ≤ ‖Q.embed f‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  have he := (Hilbert.sample p hp).norm_expand S (fun y => average K q S Q y f)
  rw [stage,box_apply]
  exact he.le.trans (square S Q hk (Hilbert.sample p hp) f)

theorem stage_law (S : Finset Site) (f : E) :
    (Hilbert.sample p hp).law (stage Q K p S f) = Q.law f := by
  let R := Hilbert.sample p hp
  rw [← R.total_average S,stage,box_apply]
  simp_rw [R.average_expand (show S ⊆ S from le_rfl)]
  exact law S Q hk R f

theorem stage_one (S : Finset Site) : stage Q K p S B.one = (Hilbert.tests p).one := by
  let R := Hilbert.sample p hp
  have hv : ‖(Hilbert.tests p).one‖^2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    exact R.law_one
  have hu : ‖stage Q K p S B.one‖^2 = 1 := by
    have he := R.norm_expand S (fun y => average K q S Q y B.one)
    simp_rw [one S Q hk R,one_pow,mul_one,total] at he
    rw [stage,box_apply]
    simp_rw [one S Q hk R]
    exact he
  have hd : ⟪(Hilbert.tests p).one,stage Q K p S B.one⟫ = 1 :=
    (stage_law Q hk hp S B.one).trans Q.law_one
  apply Eq.symm
  rw [← sub_eq_zero,← norm_eq_zero]
  have hs := norm_sub_sq_real (Hilbert.tests p).one (stage Q K p S B.one)
  rw [hv,hu,hd] at hs
  nlinarith only [hs]

variable [Nonempty A]

theorem difference (h : S ⊆ T) (f : E) :
    ‖stage Q K p S f - stage Q K p T f‖ ^ 2 =
      ‖stage Q K p T f‖^2 - ‖stage Q K p S f‖^2 := by
  let R := Hilbert.sample p hp
  have he := R.pythagoras S (box (D := Hilbert.tests p) Q K T f)
  rw [localize Q R hk h] at he
  exact he

theorem cauchy (f : E) : CauchySeq (fun n => stage Q K p (L.box n) f) := by
  let a (n : ℕ) := ‖stage Q K p (L.box n) f‖ ^ 2
  have hm : Monotone a := by
    intro i j h
    apply sub_nonneg.mp
    change 0 ≤ ‖stage Q K p (L.box j) f‖^2 - ‖stage Q K p (L.box i) f‖^2
    rw [← difference Q hk hp (L.increase h)]
    exact sq_nonneg _
  have hb : BddAbove (Set.range a) := by
    refine ⟨‖Q.embed f‖^2,Set.forall_mem_range.mpr fun n => ?_⟩
    exact pow_le_pow_left₀ (norm_nonneg _) (stage_norm Q hk hp _ f) _
  refine cauchySeq_of_le_tendsto_0' (fun n => Real.sqrt ((⨆ i, a i) - a n)) ?_ ?_
  · intro n m h
    rw [dist_eq_norm,← Real.sqrt_sq (norm_nonneg _),difference Q hk hp (L.increase h)]
    exact Real.sqrt_le_sqrt (sub_le_sub (le_ciSup hb m) le_rfl)
  simpa only [sub_self,Real.sqrt_zero] using
    ((tendsto_const_nhds (x := ⨆ i, a i)).sub (tendsto_atTop_ciSup hm hb)).sqrt

theorem exists_predictor :
    ∃ T : E →L[ℝ] Hilbert p, ∀ f,
      Tendsto (fun n => stage Q K p (L.box n) f) atTop (𝓝 (T f)) := by
  choose g hg using fun f => cauchySeq_tendsto_of_complete (cauchy Q L hk hp f)
  let G : E →ₗ[ℝ] Hilbert p :=
    { toFun := g
      map_add' := fun x y => tendsto_nhds_unique (hg (x+y))
        (((hg x).add (hg y)).congr fun n => (map_add (stage Q K p (L.box n)) x y).symm)
      map_smul' := fun c x => tendsto_nhds_unique (hg (c • x))
        (((hg x).const_smul c).congr fun n => (map_smul (stage Q K p (L.box n)) c x).symm) }
  have hb (f : E) : ‖G f‖ ≤ ‖Q.embed‖ * ‖f‖ :=
    (le_of_tendsto (hg f).norm (Eventually.of_forall fun n => stage_norm Q hk hp _ f)).trans
      (Q.embed.le_opNorm f)
  exact ⟨G.mkContinuous ‖Q.embed‖ hb,hg⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Reverse
