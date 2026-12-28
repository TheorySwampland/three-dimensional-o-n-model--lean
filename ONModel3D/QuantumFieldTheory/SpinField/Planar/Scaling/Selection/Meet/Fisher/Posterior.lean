module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher.Refine

/-! The bulk lower bound remains true for the posterior of the
entire next lattice. We enlarge the fine table to contain the current
output support and then take the strong projection limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher

open Reading Reference Erase Finset Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Reading.Tests A E} {p q r : Letters A} {b : ℕ} {K : Channel b A}
    {U S V : Finset Site} {κ : ℝ} (Q : Sample B q) (hk : K.push q = r)

include hk in
theorem stage (h : K.support S ⊆ V) (g : (↥V → A) → ℝ) :
    Coefficient.feedback (Taylor.table q Q.positive V) (Taylor.kernel h) g g =
      ‖Q.embed (B.expand V g)‖^2 - ‖Reverse.stage Q K r S (B.expand V g)‖^2 := by
  rw [diagonal,Taylor.push_mean,Q.norm_expand,Reverse.stage,Reverse.box_apply,hk]
  simp_rw [Taylor.reverse Q h]
  exact congrArg (_ - ·) ((Hilbert.sample r (Reverse.positive hk)).norm_expand S _).symm

variable (a d : A) {J : Finset (↥V)} {f : (↥V → A) → ℝ}

include hk in
theorem finite (hp : Private K) (hf : Floor K κ) (hκ : 0 < κ) (hu : κ ≤ 1)
    (hU : K.cell ⊆ U) (hl : Local a d U J f)
    (hp' : ∀ W x, 0 < entries p W x) (hq : K.push p = q)
    (g : (↥V → A) → ℝ) (S : Finset Site) :
    κ^2 / (1+κ^2) * energy (entries q V) J (toggle a d) g -
      energy (entries q V) J (toggle a d) (f-g) ≤
        2 * (offsets U).card *
          (‖Q.embed (B.expand V g)‖^2 - ‖Reverse.stage Q K r S (B.expand V g)‖^2) := by
  let W := V ∪ K.support S
  have h : V ⊆ W := subset_union_left
  have hs : K.support S ⊆ W := subset_union_right
  have hb := channel a d hs hp hf hκ hu hU (refine_local a d h hl)
    hp' Q.positive hq (g ∘ project h)
  have he : f ∘ project h - g ∘ project h = (f-g) ∘ project h := rfl
  rw [stage Q hk,← B.expand_refine,he,refine_energy a d h Q,refine_energy a d h Q] at hb
  exact hb

theorem full (hp : Private K) (hf : Floor K κ) (hκ : 0 < κ) (hu : κ ≤ 1)
    (hU : K.cell ⊆ U) (hl : Local a d U J f)
    (hp' : ∀ W x, 0 < entries p W x) (hq : K.push p = q) (g : (↥V → A) → ℝ) :
    κ^2 / (1+κ^2) * energy (entries q V) J (toggle a d) g -
      energy (entries q V) J (toggle a d) (f-g) ≤
        2 * (offsets U).card *
          (‖Q.embed (B.expand V g)‖^2 - ‖Reverse.posterior Q hk (B.expand V g)‖^2) := by
  have ht := (Reverse.convergence Q hk (B.expand V g)).norm.pow 2
  exact ge_of_tendsto (tendsto_const_nhds.mul (tendsto_const_nhds.sub ht))
    (Eventually.of_forall fun n => finite Q hk a d hp hf hκ hu hU hl hp' hq g (cubes.box n))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher
