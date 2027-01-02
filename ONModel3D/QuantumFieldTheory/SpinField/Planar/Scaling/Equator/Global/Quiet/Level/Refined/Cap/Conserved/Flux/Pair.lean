module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Flux.Energy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Grade.Silent

/-! Two-point rigid tests are the one-point matrix elements of the actual shell vectors. The same local cutoff works for an arbitrary exterior word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Flux

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory
open Stress (magneticExtension Tensor wardPartial wardPartial_apply)
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Mirror (has_scale flow_outer polarize polarize_single)
open Stress.Multiple.Expansion (outerState)
open Stress.Visible.Spin (Family)
open Stress.WardFlux
open scoped Topology ContDiff RealInnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ d r t s : ℝ} {n : ℕ}
    {x : Point 2} {y : Config 2 n} {v : Space G Δ} {V : Family (Space G Δ)}
    {a b i j : Fin 3}
variable (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)


open Stress.WardFlux.Single

def rows (T : Family (Primary G Δ d)) : Family (Space G Δ) := fun i j => (T i j).val

def Pair (G : ScalarStressKernel 2 (Fin 2)) (Δ d : ℝ) (V : Family (Space G Δ))
    (m : Fin 2) (U : Point 2 → Point 2) : Prop :=
  ∀ (l : Fin 1 → Fin 2) (z : Config 2 1), Good z →
    localCharge (kernel G Δ d V) (Fin.cons m l) (exterior z) U (bell 4 0) = 0

structure Two (G : ScalarStressKernel 2 (Fin 2)) (Δ d : ℝ) (V : Family (Space G Δ)) : Prop where
  force : ∀ (m : Fin 2) (v : Point 2), Pair G Δ d V m (fun _ => v)
  torque : ∀ (m : Fin 2) (R : Tensor), R.transpose = -R → Pair G Δ d V m (velocity R 0)

variable {m : Fin 2} {U : Point 2 → Point 2} {e : ℝ} {w : Space G Δ}

theorem Acts.silent (ha : Acts G Δ d V m U w) (he : Eigen G Δ e w) (hp : Pair G Δ d V m U) :
    (⟨w,he⟩ : Grade.level G Δ e) ∈ Grade.silent G Δ e := by
  refine Grade.mem_silent.mpr fun l z hz => ?_
  change ⟪w,state G Δ l z⟫ = 0
  rw [ha _ hz]
  exact mul_eq_zero_of_right _ (hp _ _ hz)

theorem Acts.vanish (ha : Acts G Δ d V m U w) (hw : w = 0)
    (l : Fin n → Fin 2) (hy : Good y) :
    localCharge (kernel G Δ d V) (Fin.cons m l) (exterior y) U (bell 4 0) = 0 := by
  have h := ha l hy
  rw [hw,inner_zero_left] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (inv_ne_zero (size_pos Δ hy).ne')

theorem smooth_velocity (R : Tensor) (v : Point 2) : ContDiff ℝ ∞ (velocity R v) := by
  refine contDiff_pi.mpr fun i => ?_
  simp only [velocity,Pi.add_apply,Matrix.mulVec,dotProduct]
  fun_prop

theorem charge_add (H : Fields G) (l : Fin n → Fin 2) (hy : Function.Injective y)
    {i : Fin n} {g : Point 2 → ℝ} (hg : Captures g y i) (R : Tensor) (v : Point 2) :
    localCharge G l y (velocity R v) g =
      localCharge G l y (velocity R 0) g + localCharge G l y (fun _ => v) g := by
  unfold localCharge
  rw [← integral_add (H.local_integrable l hy hg (smooth_velocity R 0))
    (H.local_integrable l hy hg contDiff_const)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [current,velocity,Pi.add_apply,Pi.zero_apply,add_zero,mul_add,Finset.sum_add_distrib,add_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Flux
end
