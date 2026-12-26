module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed.Interpolate

/-! A planar word admits exact interpolation at a single ordinary label.
With two exceptional ordinary labels, its interpolation error is at most the same-sign word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed

open Filter MeasureTheory
open Tensor (point corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open Selector
open Selector.Circle (skew skew_bounds look)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {n R : ℕ} {f g h : Fin N → ℝ} {W : List (Label N)}

def Planar (g : Fin N → ℝ) (W : List (Label N)) :=
  ∀ d ∈ W, d.dir = g ∨ d.dir = -g

theorem planar_good (hg : ∑ a ∈ Finset.univ.erase i, g a ^ 2 = 1)
    (hW : Planar g W) (k : Fin W.length) :
    ∑ a ∈ Finset.univ.erase i, (W.get k).dir a ^ 2 ≤ 1 := by
  rcases hW _ (List.get_mem W k) with h | h <;> simp only [h,Pi.neg_apply,neg_sq,hg,le_refl]

theorem row_cons (b : Fin n → Bool) (v : Fin n → Fin N → ℝ) (p : Fin n → Site)
    (f : Fin N → ℝ) (x : Site) :
    row (Fin.cons false b) (start f v) (Fin.cons x p) = leg f x :: row b v p := by
  simp [row,List.ofFn_succ,start,leg]

theorem row_get (W : List (Label N)) :
    row (fun k => (W.get k).twice) (fun k => (W.get k).dir) (fun k => (W.get k).site) = W := by
  simp [row]

theorem Context.plane (H : Context i j β ν)
    (hf : ∑ a ∈ Finset.univ.erase i, f a ^ 2 ≤ 1) (hg : ∑ a ∈ Finset.univ.erase i, g a ^ 2 = 1)
    (hW : Planar g W) (x : Site) :
    mean i j ν R (leg f x :: W) = (1 - ratio i f g) * mean i j ν R (leg g x :: W) +
      ratio i f g * mean i j ν R (leg (-g) x :: W) := by
  have ht := interpolate_word (R := R) H.state H.ne
    (Fin.cons x (fun k => (W.get k).site) : Fin (W.length + 1) → Site)
    (D := doubles (Fin.cons false fun k => (W.get k).twice)) (by simp [doubles])
    hf hg le_rfl (planar_good hg hW) (planar_good hg hW) (fun k => .inl (hW _ (List.get_mem W k)))
  rw [zero_mul,abs_nonpos_iff,sub_eq_zero,← mean_row,← mean_row,← mean_row,row_cons,row_cons,row_cons,
    row_get] at ht
  exact ht

theorem Context.plane_error (H : Context i j β ν)
    (hf : ∑ a ∈ Finset.univ.erase i, f a ^ 2 ≤ 1) (hg : ∑ a ∈ Finset.univ.erase i, g a ^ 2 = 1)
    (hh : ∑ a ∈ Finset.univ.erase i, h a ^ 2 ≤ 1) (hW : Planar g W) (x y : Site) :
    |mean i j ν R (leg f x :: leg h y :: W) -
      ((1 - ratio i f g) * mean i j ν R (leg g x :: leg h y :: W) +
        ratio i f g * mean i j ν R (leg (-g) x :: leg h y :: W))| ≤
      mean i j ν R (leg g x :: leg (-g) y :: W) := by
  let p : Fin (W.length+1) → Site := Fin.cons y fun k => (W.get k).site
  let b : Fin (W.length+1) → Bool := Fin.cons false fun k => (W.get k).twice
  let D := doubles (Fin.cons false b : Fin (W.length+2) → Bool)
  let v := fun k => (W.get k).dir
  have hr (k : Fin (W.length+1)) : (start h v k = g ∨ start h v k = -g) ∨
      ((1:ℝ) ≤ 1 ∧ k.succ ∉ D ∧ start (-g) v k = -g ∧
        ∀ l, l ≠ k → start h v l = start (-g) v l) := by
    refine Fin.cases ?_ (fun l => ?_) k
    · refine .inr ⟨le_rfl,by simp [D,doubles,b],rfl,fun l => ?_⟩
      exact Fin.cases (by simp) (fun k _ => by simp [start]) l
    · exact .inl (by simpa [start,v] using hW _ (List.get_mem W l))
  have ht := interpolate_word (R := R) H.state H.ne (Fin.cons x p) (by simp [D,doubles] : 0 ∉ D)
    hf hg zero_le_one (start_good hh (planar_good hg hW))
    (start_good (by simpa only [Pi.neg_apply,neg_sq] using hg.le :
      ∑ a ∈ Finset.univ.erase i, (-g) a ^ 2 ≤ 1) (planar_good hg hW)) hr
  simp only [one_mul,D,← mean_row,row_cons,p,b,row_get] at ht
  exact ht


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed
end
