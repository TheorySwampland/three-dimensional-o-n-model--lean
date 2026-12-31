module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Line
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Bearing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Bound
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The intermediate angular stages have invisible boundaries after physical placement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack

open Set Metric Real
open Bow.Fan (Chart Rim Wide Sweep)
open Latitude (widths belt)
open scoped ComplexConjugate

variable {g : Chart} {r b β θ : ℝ}
    {C h U : ℝ} {z : ℂ} {X Y : ℝ → Set ℂ}

open Bow.Fan (reach side direction)
open scoped RealInnerProductSpace


variable {φ s t : ℝ}


open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open Cell (Seam)
open scoped Pointwise

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {M : Set ℂ → VonNeumannAlgebra H} {k : ℝ}

local notation "N" => planeNet G.net

theorem half_open (g : Chart) (r t : ℝ) : IsOpen (half g r t) := by
  apply isOpen_lt continuous_const
  unfold localPoint
  fun_prop

theorem stage_open (g : Chart) (r b U t : ℝ) : IsOpen (stage g r b U t) :=
  (first_open _ _ _ _).union ((last_open _ _ _ _).inter (half_open _ _ _))

theorem half_seam (w : Seamless N) (hg : Corner.Rotations G ξ)
    (v : Sites g r) (hk : 0 < k) (t : ℝ) :
    Seam (placed N k) (frontier (half g r t)) := by
  let u := sin t * (ray g r).re + cos t * (ray g r).im
  let v' := sin t * (ray g r).im - cos t * (ray g r).re
  let c := u*(g.center r).re + v'*(g.center r).im
  have hu : u ≠ 0 ∨ v' ≠ 0 := by
    have hn := congrArg (fun q : ℝ => q^2) v.ray_norm
    rw [Complex.sq_norm,Complex.normSq_apply] at hn
    have he : u^2 + v'^2 = 1 := by
      unfold u v'
      linear_combination ((ray g r).re^2 + (ray g r).im^2) * sin_sq_add_cos_sq t + hn
    by_contra! hh
    rw [hh.1,hh.2] at he
    norm_num at he
  have he : half g r t = {z : ℂ | c < u*z.re+v'*z.im} := by
    ext z
    simp only [half,localPoint,mem_ofPred_eq,Complex.mul_re,Complex.mul_im,
      Complex.sub_re,Complex.sub_im,Complex.conj_re,Complex.conj_im]
    unfold c u v'
    constructor <;> intro h <;> linarith only [h]
  have hf : frontier (half g r t) ⊆ {z : ℂ | u*z.re+v'*z.im = c} := by
    have hi : closure (half g r t) ⊆ {z : ℂ | c ≤ u*z.re+v'*z.im} :=
      closure_minimal (by rw [he]; simp only [Set.subset_def,mem_ofPred_eq]; exact fun _ hz => hz.le)
        (isClosed_le continuous_const (by fun_prop))
    intro z hz
    refine le_antisymm (le_of_not_gt ?_) (hi hz.1)
    intro h
    apply hz.2
    rw [(half_open _ _ _).interior_eq,he]
    exact h
  have hm := Biarc.line w hg hu (k*c)
  refine ⟨isClosed_frontier,fun {A} ho hb =>
    le_antisymm ?_ ((w.placed hk).planar.isotone sdiff_subset)⟩
  change N (k • A) ≤ N (k • (A \ frontier (half g r t)))
  rw [hm.remove (ho.smul₀ hk.ne') (hb.smul₀ k),smul_set_sdiff₀ hk.ne']
  refine w.planar.isotone fun z hz => ⟨hz.1,?_⟩
  rintro ⟨x,hx,rfl⟩
  apply hz.2
  change u*(k • x).re + v'*(k • x).im = k*c
  rw [Complex.smul_re,Complex.smul_im,smul_eq_mul,smul_eq_mul,← (hf hx : u*x.re + v'*x.im = c)]
  ring

theorem stage_seam (w : Seamless N) (hg : Corner.Rotations G ξ)
    (v : Sites g r) (hk : 0 < k) (t : ℝ) (hb : 0 < b) (hu : 0 ≤ U) :
    Seam (placed N k) (frontier (stage g r b U t)) := by
  have m := w.placed hk
  have hs := last_seam m v.pos hb hu
  exact Cell.rim_union m (Cell.rim_inter m (Cell.disk m _ (size_pos v.pos (-b))) hs)
    (Cell.rim_inter m hs (half_seam w hg v hk t))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack
