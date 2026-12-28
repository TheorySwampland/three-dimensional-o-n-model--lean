module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Signed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Posterior.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Resample

/-!
# The transverse mirror norm and the odd projection
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Fold

open Critical NonGaussian MeasureTheory Filter
open Shell (mirror mirror_nonneg)
open scoped Topology ENNReal


open Displacement.Odd

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r s m : ℕ}
    {X Y : Observable}


open Displacement.Posterior (Local)
open Mesh.Grid (centered)
open QFTInfra.LatticeMaximalCorrelation (shift axisReflection)

variable {a : ℝ}

theorem local_flip (h : Local r X) : Local r (flip X) :=
  ⟨h.bounded.reindex _, fun _ _ e => h.depends fun _ hx => e _ (M_mem.mpr hx)⟩

theorem local_sub (h : Local r X) (g : Local r Y) : Local r (X-Y) :=
  ⟨h.bounded.sub g.bounded, fun _ _ e => congrArg₂ (· - ·) (h.depends e) (g.depends e)⟩

theorem local_skew (h : Local r X) : Local r (skew X) := local_sub h (local_flip h)

theorem local_center (h : Local r X) (ν : ProbabilityMeasure (SpinConfiguration 2)) :
    Local r (centered ν X) :=
  ⟨h.bounded.sub (.of_continuous continuous_const),
    fun _ _ e => congrArg (· - ∫ ω, X ω ∂ν.toMeasure) (h.depends e)⟩

theorem local_box (h : Local r X) (ν : ProbabilityMeasure (SpinConfiguration 2)) :
    InBox ν r X := inBox_bounded ν h.bounded h.depends

theorem mirror_flip (hν : IsFreeBoundaryState betaChi ν) (hX : IsBoundedObservable X) (s : ℕ) :
    mirror ν (flip X) s = mirror ν X s := by
  have ht : IsBoundedObservable (turn s X) := hX.reindex _
  have he := Shell.integral_flip hν 0 0 (hX.mul ht).1
  have eq : QFTInfra.Lattice.MaximalCorrelation.axisReflection 0 0 = M :=
    (Odd.Parity.axial_point 0).symm
  rw [eq] at he
  apply congrArg Real.sqrt
  refine Eq.trans ?_ he
  refine integral_congr_ae (.of_forall fun ω => ?_)
  change X (ω ∘ M) * X ((ω ∘ axisReflection 2 (2*s)) ∘ M) =
    X (ω ∘ M) * X ((ω ∘ M) ∘ axisReflection 2 (2*s))
  exact congrArg (_ * ·) (congrArg X (funext fun x => congrArg ω (commute s x)))

theorem mirror_skew (hν : IsFreeBoundaryState betaChi ν) (hX : Local r X) (hr : r ≤ s) :
    mirror ν (skew X) s ≤ 2 * mirror ν X s := by
  have hu := sub_le hν (local_box (hX.mono hr) ν) (local_box (local_flip (hX.mono hr)) ν)
  rw [mirror_flip hν hX.bounded, ← two_mul] at hu
  exact hu

theorem skew_neg (X : Observable) : skew (-X) = -skew X := by
  funext ω
  change -X ω - -(flip X ω) = -(X ω - flip X ω)
  ring

theorem skew_add (X Y : Observable) : skew (X+Y) = skew X + skew Y := by
  rw [skew, flip_add, add_sub_add_comm]
  rfl

theorem skew_smul (a : ℝ) (X : Observable) : skew (a • X) = a • skew X := by
  rw [skew, flip_smul, ← smul_sub]
  rfl

theorem mirror_neg (ν : ProbabilityMeasure (SpinConfiguration 2)) (X : Observable) (s : ℕ) :
    mirror ν (-X) s = mirror ν X s := by simp [mirror]

theorem shift_sub_center (ν : ProbabilityMeasure (SpinConfiguration 2)) (u : Site) (X : Observable) :
    shift u X - X = shift u (centered ν X) - centered ν X := by
  funext ω
  simp only [shift, centered, Function.comp_apply, Pi.sub_apply, sub_sub_sub_cancel_right]

theorem skew_change (hν : IsFreeBoundaryState betaChi ν) (hX : Local r X)
    {l : ℕ} (hr : 8*r ≤ s) (hl : 8*l ≤ s) (hs : 0 < s) {u : Site} (hu : u ∈ box l) :
    mirror ν (skew (shift u X - X)) s ≤
      2 * ((3 * rate * l / s) * mirror ν (centered ν X) (s/2)) := by
  have h₁ := local_sub (hX.translate hu) (hX.mono (Nat.le_add_right r l))
  refine (mirror_skew hν h₁ (by omega)).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  rw [shift_sub_center ν]
  exact change_le hν (local_box (local_center hX ν) ν) hr hl hs hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Fold
end
