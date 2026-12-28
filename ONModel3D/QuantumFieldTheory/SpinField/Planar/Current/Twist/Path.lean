module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Lattice
public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Negative
public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Graph
public import ONModel3D.StatisticalMechanics.Cylinder.Slab.Append
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Direction

/-! Real transfer paths with both endpoints pinned to constant spins.
The half-weight at either pin is independent of its direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Cycle

open StatisticalMechanics NonGaussian MeasureTheory
open PhaseDiagram.XY (inner_eq)
open LayerBridge.Twist (quarter re_div_quarter)
open FixedCenter.Large.Cylinder (path)
open LeeYang (prior projection)
open scoped InnerProductSpace

variable {B : Finset Site} {n : ℕ}

def fixed (B : Finset Site) (z : Circle) : Pattern 2 B :=
  fun _ => PhaseDiagram.XY.point.symm z

def scale (B : Finset Site) : ℝ := Real.exp (potential B (fixed B 1) / 2)

def realLink (B : Finset Site) : C(Pattern 2 B × Pattern 2 B, ℝ) :=
  ⟨fun p => (link B 0 p).re, Complex.continuous_re.comp (link B 0).continuous⟩

theorem realLink_eq (x y : Pattern 2 B) :
    realLink B (x,y) =
      Real.exp (potential B x / 2) * Prism.kernel 2 B betaChi x y *
      Real.exp (potential B y / 2) := by
  simp only [realLink, ContinuousMap.coe_mk, link_zero, Complex.ofReal_re]

theorem cast_realLink (x y : Pattern 2 B) : (realLink B (x,y) : ℂ) = link B 0 (x,y) := by
  rw [realLink_eq, link_zero]

theorem realLink_symm (x y : Pattern 2 B) : realLink B (x,y) = realLink B (y,x) := by
  rw [realLink_eq, realLink_eq, Prism.kernel_symm betaChi x y]
  ring

theorem fixed_potential (B : Finset Site) (z : Circle) :
    potential B (fixed B z) = potential B (fixed B 1) := by
  rw [potential_eq, potential_eq]
  simp only [FixedCenter.Large.Cylinder.lateral, fixed, real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere]

theorem fixed_link {z : Circle} {i : Fin (2 : ℕ+)}
    (hz : ∀ x : Spin 2, PhaseDiagram.XY.re (PhaseDiagram.XY.point x / z) = x.val i)
    (x : Pattern 2 B) :
    (realLink B (x, fixed B z) : ℂ) = (scale B : ℂ) * Column.source B i x := by
  have he : Prism.kernel 2 B betaChi x (fixed B z) =
      Real.exp (projection (fun _ => betaChi) i x) := by
    rw [Prism.kernel_apply, projection, Finset.mul_sum]
    refine congrArg Real.exp (Finset.sum_congr rfl fun k _ => ?_)
    rw [inner_eq, fixed, Homeomorph.apply_symm_apply, hz]
  rw [realLink_eq, he, fixed_potential]
  simp only [Column.source, scale, ContinuousMap.coe_mk, Real.exp_add, Complex.ofReal_mul]
  ring

theorem fixed_first (x : Pattern 2 B) :
    (realLink B (fixed B 1, x) : ℂ) = (scale B : ℂ) * wall B x := by
  rw [realLink_symm]
  refine fixed_link (i := 0) (z := 1) (fun s => ?_) x
  rw [div_one]
  exact congrFun (congrArg Prod.fst (Critical.Amplitude.coords_points (fun _ : Unit => s))) ()

theorem fixed_second (x : Pattern 2 B) :
    (realLink B (x, fixed B quarter) : ℂ) = (scale B : ℂ) * Column.source B 1 x := by
  refine fixed_link (i := 1) (z := quarter) (fun s => ?_) x
  rw [re_div_quarter]
  exact congrFun (congrArg Prod.snd (Critical.Amplitude.coords_points (fun _ : Unit => s))) ()

/-- There are n + 1 variable rows between the pins. -/
def arc (x y : Pattern 2 B) (s : Fin (n+1) → Pattern 2 B) : ℝ :=
  realLink B (x, s 0) * path (realLink B) s * realLink B (s (Fin.last n), y)

theorem continuous_arc (x y : Pattern 2 B) : Continuous (arc (n := n) x y) :=
  (((realLink B).continuous.comp (continuous_const.prodMk (continuous_apply 0))).mul
    (FixedCenter.Large.Cylinder.continuous_path _)).mul
    ((realLink B).continuous.comp ((continuous_apply (Fin.last n)).prodMk continuous_const))

theorem cast_path (s : Fin (n+1) → Pattern 2 B) :
    ((path (realLink B) s : ℝ) : ℂ) = Column.path B 0 n 0 s := by
  simp only [path, Column.path, Complex.ofReal_prod, cast_realLink, Pi.zero_apply]

def arcZ (n : ℕ) (x y : Pattern 2 B) : ℝ :=
  ∫ s, arc x y s ∂Measure.pi fun _ : Fin (n+1) => prior ↥B 2

theorem arcZ_symm (n : ℕ) (x y : Pattern 2 B) : arcZ n x y = arcZ n y x := by
  rw [arcZ, arcZ, Cylinder.Slab.integral_rev]
  refine integral_congr_ae (.of_forall fun s => ?_)
  have he : path (realLink B) (fun j => s j.rev) = path (realLink B) s := by
    refine Fintype.prod_equiv Fin.revPerm _ _ fun j => ?_
    dsimp only
    rw [Fin.rev_castSucc, Fin.rev_succ, realLink_symm]
    rfl
  dsimp only
  rw [arc, arc, he, Fin.rev_zero, Fin.rev_last, realLink_symm x, realLink_symm _ y]
  ring

theorem arcZ_eq (R n : ℕ) (z : Circle) (i : Fin (2 : ℕ+))
    (he : ∀ x : Pattern 2 (base R),
      (realLink (base R) (x, fixed (base R) z) : ℂ) =
        (scale (base R) : ℂ) * Column.source (base R) i x) :
    arcZ n (fixed (base R) 1) (fixed (base R) z) = scale (base R) ^ 2 * Patch.joint R n i := by
  let B := base R
  have hc := Column.path_integral B 0 n 0 (wall B) (Column.source B i)
  have htravel : Column.travel B 0 n 0 = step B 0 ^ n := Column.travel_const B fun _ _ _ => rfl
  rw [htravel] at hc
  have hj := joint_eq R n i
  rw [FixedCenter.Large.Charge.dot] at hj
  simp only [Complex.conj_eq_iff_im.mpr (wall_real _ _).1] at hj
  apply Complex.ofReal_injective
  rw [arcZ, ← integral_complex_ofReal, Complex.ofReal_mul, hj, ← hc, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun s => ?_)
  dsimp only
  rw [arc, Complex.ofReal_mul, Complex.ofReal_mul, fixed_first, he, cast_path, Complex.ofReal_pow]
  unfold B
  ring

theorem arcZ_parallel (R n : ℕ) :
    arcZ n (fixed (base R) 1) (fixed (base R) 1) =
      scale (base R) ^ 2 * aligned (base R) n := by
  rw [← joint_aligned R n]
  exact arcZ_eq R n 1 0 fun x => by rw [realLink_symm]; exact fixed_first _

theorem arcZ_orthogonal (R n : ℕ) :
    arcZ n (fixed (base R) 1) (fixed (base R) quarter) =
      scale (base R) ^ 2 * Patch.joint R n 1 :=
  arcZ_eq R n quarter 1 fixed_second

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Cycle
end
