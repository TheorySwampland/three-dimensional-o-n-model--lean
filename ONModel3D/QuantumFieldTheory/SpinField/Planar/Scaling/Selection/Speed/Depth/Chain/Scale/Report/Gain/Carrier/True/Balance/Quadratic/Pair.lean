module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Display
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Predict

/-! Estimate a translated conditional covariance through a smaller
box. Both tests fit in the inner region before and after recentering. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset MeasureTheory Reference NonGaussian
open Meet.Reading (Hilbert)
open Meet.Taylor (table)
open Meet.Restart.Layer (translate)
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Critical.Cut (box_subset)
open scoped Classical

variable {X A : Type} [Fintype X] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} {hq : ∀ S x, 0 < entries q S x}
    {P : Precision} {s k N n m i j : ℕ} {p : Marginals X} {b : X → A}
    {v z : Site} {f g : Word X s → ℝ}

/-- Laws for the two finite boxes used to recenter a pair of local tests. -/
structure Pairing (P : Precision) (p : Marginals X) (b : X → A)
    (hq : ∀ S x, 0 < entries q S x) (k s N : ℕ) : Prop where
  order : 2 ≤ k
  large : 16 ≤ s
  size : 72*s ≤ N
  within : Within P N
  coherent : Coherent p
  send : ∀ n, Image (p n) (table q hq (box n)) (terminal b)
  near : ∃ ε, Shield (p N) b (9*s) (box_subset (by omega : 24*s ≤ N)) ε ∧ ε ≤ (P.err 1)^k
  far : ∃ ε, Shield (p N) b s (box_subset (by omega : 3*s ≤ N)) ε ∧ ε ≤ (P.err 1)^k

theorem Pairing.pos (h : Pairing P p b hq k s N) : 0 < k := lt_of_lt_of_le (by decide) h.order

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype X] in
theorem placed_crop (hw : StatisticalMechanics.move z (box n) ⊆ box N)
    (hu : StatisticalMechanics.move v (box s) ⊆ box n) (f : Word X s → ℝ) :
    placed f n v ∘ crop hw = placed f N (z+v) := by
  have hi : StatisticalMechanics.move (z+v) (box s) ⊆ box N := by
    rw [← move_twice]
    exact (map_subset_map.mpr hu).trans hw
  funext x
  rw [Function.comp_apply,placed,placed,dite_eq_left hu,dite_eq_left hi]
  exact congrArg f (funext fun i => congrArg x (Subtype.ext (add_assoc z v i.val).symm))

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype X] in
theorem placed_reads (hv : v ∈ box n) (hm : n+s ≤ m) (f : Word X s → ℝ) :
    ReadsOn (fun i : ↥(box N) => i.val ∈ box m) (placed f N v) := by
  intro x y he
  unfold placed
  split
  · rename_i hi
    exact congrArg f (funext fun i => he (atSite hi i) (add_inside hv i.property hm))
  rfl

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem expect_cov {I : Type} (u : X → I) (p : Law X) (f g : X → ℝ) :
    expect p u (cov p u f g) = cov p u f g := by
  rw [cov_center]
  exact funext (expect_known p (sees_expect p _ _))

def jointTerm (p : Marginals X) (b : X → A) (hq : ∀ S x, 0 < entries q S x)
    (N : ℕ) (f g : Word X s → ℝ) (z v : Site) :=
  predictor (p N) b hq (cov (p N) (terminal b) (placed f N z) (placed g N v))

theorem Pairing.recenter (h : Pairing P p b hq k s N) (hh : Homogeneous q)
    (hf : ∀ x, |f x| ≤ P.H^16) (hg : ∀ x, |g x| ≤ P.H^16)
    (hz : z ∈ box (8*s)) (hv : v ∈ box (8*s)) (hzv : z+v ∈ box (8*s)) :
    NormLE q k (P.err 34)
      (jointTerm p b hq N f g z (z+v) - translate hh z (jointTerm p b hq (64*s) f g 0 v)) := by
  have hN := h.size
  have hw := move_inside hz (by omega : 8*s + 64*s ≤ N)
  have h₀ : (0:Site) ∈ box (8*s) := Critical.mem_box_norm.mpr (by simp)
  have hf' := placed_crop hw (move_inside h₀ (by omega : 8*s+s ≤ 64*s)) f
  rw [add_zero] at hf'
  have hg' := placed_crop hw (move_inside hv (by omega : 8*s+s ≤ 64*s)) g
  obtain ⟨ε,hsh,he⟩ := h.near
  have hu := hsh.pair h.pos (P.err_nonneg 1) he (h.coherent hw) (sees_crop b hw)
    (sees_center b hw (move_inside (neg_inside hz) (by omega)) _)
    (P.pow_pos 16) (placed_bound (P.pow_pos 16).le hf (64*s) 0)
    (by rw [hf']; exact placed_reads hz (by omega) f)
    (P.pow_pos 16) (placed_bound (P.pow_pos 16).le hg (64*s) v)
    (by rw [hg']; exact placed_reads hzv (by omega) g)
  rw [hf',hg'] at hu
  refine Image.align (h.send N) (h.send (64*s)) hh hw h.pos ?_
  simp only [expect_cov]
  refine hu.mono ?_
  rw [mul_assoc 20,← pow_add,mul_assoc, P.err_mul]
  exact P.err_increase (by norm_num) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
