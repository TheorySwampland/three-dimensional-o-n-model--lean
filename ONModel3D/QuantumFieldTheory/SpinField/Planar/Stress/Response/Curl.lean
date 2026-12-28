module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Section
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Bound
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! The curl of the divergence of the diagonal projection is a mixed
derivative of the difference of the first two diagonal entries. This derivative
is positive at one explicit separated configuration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response

open Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT Geometry
open scoped Topology ContDiff

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}

def move (i : Fin 3) : Triple := (Pi.single i 1, 0)

def centerDerivative (i : Fin 3) (F : Triple → ℝ) (p : Triple) : ℝ :=
  fderiv ℝ F p (move i)

/-- The test used to distinguish the two cubic parts. -/
def diagonalCurl (G : ScalarStressKernel 2 (Fin 2)) : Triple → ℝ :=
  centerDerivative 1 (centerDerivative 0 (diagonalEntry G))

theorem smooth_centerDerivative {p : Triple} {F : Triple → ℝ}
    (h : ContDiffAt ℝ ∞ F p) (i : Fin 3) :
    ContDiffAt ℝ ∞ (centerDerivative i F) p :=
  (h.fderiv_right (by simp)).clm_apply contDiffAt_const

theorem section_distinct {s t : ℝ} (h : 0 < s ^ 2 + t ^ 2) :
    Function.Injective (Fin.cons (sectionPoint s t).1 (sectionPoint s t).2) := by
  rw [Fin.cons_injective_iff]
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact (planar_ne_zero h) hi.symm
    · exact (planar_ne_pole s t) hi.symm
  · intro i j he
    fin_cases i <;> fin_cases j
    · rfl
    · exact (pole_ne_zero he.symm).elim
    · exact (pole_ne_zero he).elim
    · rfl

theorem contDiff_cons_triple :
    ContDiff ℝ ∞ (fun p : Triple => (Fin.cons p.1 p.2 : Config 2 3)) := by
  apply contDiff_pi.mpr
  intro i
  cases i using Fin.cases with
  | zero => exact contDiff_fst
  | succ j => exact (contDiff_apply ℝ _ j).comp contDiff_snd

theorem diagonal_smooth (hg : G.IsConformal (fun _ => Δ)) {p : Triple}
    (hp : Function.Injective (Fin.cons p.1 p.2)) :
    ContDiffAt ℝ ∞ (diagonalEntry G) p := by
  let l : Fin 3 → Fin 2 ⊕ Tensor := ![.inr (polarization .diagonal), .inl 0, .inl 0]
  have he : diagonalEntry G = (G 3 l) ∘ (fun p : Triple => Fin.cons p.1 p.2) := by
    funext q
    apply congrArg (G 3 l)
    funext i
    fin_cases i <;> rfl
  rw [he]
  exact ((hg.smooth 3 l).contDiffAt ((isOpen_injective_config 3).mem_nhds hp)).comp p
    contDiff_cons_triple.contDiffAt

theorem diagonalCurl_smooth (hg : G.IsConformal (fun _ => Δ)) {p : Triple}
    (hp : Function.Injective (Fin.cons p.1 p.2)) :
    ContDiffAt ℝ ∞ (diagonalCurl G) p :=
  smooth_centerDerivative (smooth_centerDerivative (diagonal_smooth hg hp) 0) 1

private theorem section_first (s t : ℝ) :
    HasDerivAt (fun r => sectionPoint r t) (move 0) s := by
  have h : HasDerivAt (fun r => planar r t) (Pi.single 0 1) s := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i <;> simp [planar, hasDerivAt_id', hasDerivAt_const]
  exact h.prodMk (hasDerivAt_const s (![0, pole] : Config 2 2))

private theorem section_second (s t : ℝ) :
    HasDerivAt (sectionPoint s) (move 1) t := by
  have h : HasDerivAt (planar s) (Pi.single 1 1) t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i <;> simp [planar, hasDerivAt_id', hasDerivAt_const]
  exact h.prodMk (hasDerivAt_const t (![0, pole] : Config 2 2))

/-- Mixed derivative of the actual spin-spin-stress kernel, without
discarding any subleading term. -/
theorem diagonalCurl_pos (hg : G.IsConformal (fun _ => Δ))
    (h3 : HasStressThreePoint G Δ) (hΔ : 0 < Δ) :
    0 < diagonalCurl G (sectionPoint 3 4) := by
  have hp := section_distinct (s := 3) (t := 4) (by norm_num)
  have hd := (smooth_centerDerivative (diagonal_smooth hg hp) 0).differentiableAt (by simp)
  have ht := hd.hasFDerivAt.comp_hasDerivAt 4 (section_second 3 4)
  have he : (centerDerivative 0 (diagonalEntry G) ∘ sectionPoint 3) =ᶠ[𝓝 (4 : ℝ)]
      fun t => deriv (fun s => transverse Δ s t) 3 := by
    refine Eventually.of_forall fun t => ?_
    have ht' : 0 < (3 : ℝ) ^ 2 + t ^ 2 :=
      add_pos_of_pos_of_nonneg (by norm_num) (sq_nonneg t)
    have ha := (diagonal_smooth hg (section_distinct ht')).differentiableAt (by simp)
    have hb := ha.hasFDerivAt.comp_hasDerivAt 3 (section_first 3 t)
    refine hb.deriv.symm.trans (EventuallyEq.deriv_eq ?_)
    filter_upwards [lt_mem_nhds (by norm_num : (0 : ℝ) < 3)] with s hs
    exact diagonal_section h3 (add_pos_of_pos_of_nonneg (sq_pos_of_pos hs) (sq_nonneg t))
  rw [diagonalCurl, centerDerivative]
  rw [← ht.deriv, he.deriv_eq]
  exact transverse_mixed_pos hΔ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response
end
