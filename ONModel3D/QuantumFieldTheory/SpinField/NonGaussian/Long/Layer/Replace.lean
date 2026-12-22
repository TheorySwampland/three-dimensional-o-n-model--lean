module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Layer.Definition

/-! Separate the wave at depth h from the coarser height and from every finer transformation. The two surrounding maps are unchanged when the chosen wave is resampled. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long

open Budget MeasureTheory Filter
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height
open Height.Wave hiding Table
open Height.Experiment
open scoped ENNReal Topology
namespace Layer

variable {p : Layer} {j h t u : ℕ} {b y z : Site} {x : Space}
    {ω : Table} {I : Type} {loc : I → Site} {w : List I}

def replace (p : Layer) (h : ℕ) (ω : Table) (c : Coeff) : Table :=
  Function.update ω (p.index h) c

def suffix (p : Layer) (h j : ℕ) (ω : Table) :=
  block ω p.θ (p.index h - 1) (j-(h+1))

def current (p : Layer) (h : ℕ) (ω : Table) (c : Coeff) :=
  p.level h ω ∘ phi c p.θ (p.size h)

theorem Valid.initial_replace (hp : p.Valid) (ω : Table) (h : ℕ) (c : Coeff) :
    p.initial (p.replace h ω c) = p.initial ω := by
  obtain ⟨X,η,N,hL⟩ := hp.schedule
  exact height_update hL hp.short ω (Nat.sub_le _ _) c _

theorem Valid.gradient_replace (hp : p.Valid) (ω : Table) (h : ℕ) (c : Coeff) :
    p.gradient (p.replace h ω c) = p.gradient ω := by
  rw [gradient,hp.initial_replace,gradient]

theorem Valid.level_replace (hp : p.Valid) (hh : h ≤ p.k) (ω : Table) (c : Coeff) :
    p.level h (p.replace h ω c) = p.level h ω := by
  rw [level,level,hp.initial_replace]
  have hi : p.index h + h ≤ p.s.v := (Nat.sub_add_cancel (hh.trans hp.le)).le
  funext x
  exact congrArg (p.initial ω) (block_congr hi (fun n hn _ =>
    Function.update_of_ne hn.ne' _ _) _ x)

theorem Valid.peel (hp : p.Valid) (hh : h < j) (hj : j ≤ p.k) (ω : Table) (c : Coeff) :
    p.level j (p.replace h ω c) = p.current h ω c ∘ p.suffix h j ω := by
  have hb : h ≤ p.k := hh.le.trans hj
  have hs : j-(h+1) ≤ p.index h - 1 := by
    unfold index
    have := hp.le
    omega
  have hz : p.suffix h j (p.replace h ω c) = p.suffix h j ω := by
    funext x
    apply block_congr (u := 0) (by omega : 0+(j-(h+1)) ≤ p.index h - 1)
    intro n _ hn
    apply Function.update_of_ne
    have hi : 0 < p.index h := Nat.sub_pos_of_lt (hh.trans_le (hj.trans hp.le))
    omega
  funext x
  have he : p.level j (p.replace h ω c) x = p.level h (p.replace h ω c)
      (phi (p.replace h ω c (p.index h)) p.θ (p.size h)
        (p.suffix h j (p.replace h ω c) x)) := by
    change p.initial _ (block _ _ _ j x) = _
    rw [show block (p.replace h ω c) p.θ p.s.v j x =
      block (p.replace h ω c) p.θ p.s.v (h+(j-(h+1)+1)) x by
        rw [show h+(j-(h+1)+1) = j by omega],block_add,block_succ]
    rfl
  rw [he,hp.level_replace hb,hz]
  simp only [replace,Function.update_self,current,Function.comp_apply]

theorem Valid.current_eq (hp : p.Valid) (hh : h < p.k) (ω : Table) (c : Coeff) :
    p.level (h+1) (p.replace h ω c) = p.current h ω c := by
  rw [hp.peel (Nat.lt_succ_self h) hh]
  funext x
  simp [suffix]

theorem continuous_level (p : Layer) (j : ℕ) :
    Continuous (fun u : Table × Space => p.level j u.1 u.2) :=
  (continuous_height p.δ p.k₀ p.k p.old).comp
    (continuous_fst.prodMk (continuous_block p.θ p.s.v j))

theorem continuous_derivative (p : Layer) (j : ℕ) (ω : Table) :
    Continuous (fderiv ℝ (p.level j ω)) := by
  have hf : Continuous (fderiv ℝ (p.initial ω)) :=
    (continuous_fderiv_height p.δ p.k₀ p.k p.old).comp (continuous_const.prodMk continuous_id)
  have hg : Differentiable ℝ (p.initial ω) :=
    (EuclideanSpace.proj 0 : Space →L[ℝ] ℝ).differentiable.comp
      (differentiable_compose ω p.δ p.k₀ p.k p.old)
  have hb := differentiable_block ω p.θ p.s.v j
  have hc : Continuous (fderiv ℝ (block ω p.θ p.s.v j)) :=
    (continuous_fderiv_block p.θ p.s.v j).comp (continuous_const.prodMk continuous_id)
  refine ((hf.comp hb.continuous).clm_comp hc).congr fun x => ?_
  exact (fderiv_comp x (hg _) (hb x)).symm

end Layer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long
end
