module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Signal.Quadratic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Noise.Power

/-!
# Exponential control of the signed signal law

The same interior update works for every real linear combination of
the table. Only the upper bound on the coefficients enters the pressure
argument, so the coefficients may vary with every lattice mesh.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Report

open Critical NonGaussian MeasureTheory Filter Scaling
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology InnerProductSpace

variable {ν q : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B C D v : ℝ}
    {n : ℕ → ℕ} {m A r : ℕ} {X H : Observable}

variable {V : PointSource n} {a : ℕ → Fin m → Site → SpinSpace 2}

def table (n : ℕ → ℕ) (A : ℕ) (v : ℝ) (a : ℕ → Fin m → Site → SpinSpace 2)
    (k : ℕ) : SpinConfiguration 2 → (Fin m → ℝ) := signal A (size v (n k)) (a k)

theorem table_continuous (n : ℕ → ℕ) (A : ℕ) (v : ℝ)
    (a : ℕ → Fin m → Site → SpinSpace 2) (k : ℕ) : Continuous (table n A v a k) :=
  signal_continuous _ _ _

theorem table_support (n : ℕ → ℕ) (A : ℕ) (v : ℝ)
    (a : ℕ → Fin m → Site → SpinSpace 2) (k : ℕ) (F : (Fin m → ℝ) → ℝ) :
    DependsOn (fun σ => F (table n A v a k σ)) (regionAt A v (n k) : Set Site) := by
  intro σ τ h
  exact congrArg F (funext fun i => Finset.sum_congr rfl fun x hx => by rw [h x hx])

theorem Screen.pressure (W' : Screen ν A v V)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hn : Tendsto n atTop atTop) (hv : 0 < v) (hc : 0 < C) (ha : Entries ν n v C a) :
    Pressure ν W'.P (table n A v a) := by
  intro L
  obtain ⟨D, hD, hg⟩ := ha.bounded hν hS h hn hv hc L
  obtain ⟨B, hB, hb⟩ := region_form hν hS h hn hv A hD
  refine ⟨W'.C * (4 * Real.exp (4 ^ 2 * B)), mul_pos W'.positive (by positivity), ?_⟩
  filter_upwards [hb, hg, W'.estimate] with k hfrm hw he
  obtain ⟨r, q, hout, hy, hbound⟩ := he
  let Y := regionAt A v (n k)
  let F (y : Fin m → ℝ) := Real.exp (2 * |L y|)
  have hf : IsBoundedObservable (fun σ => F (table n A v a k σ)) :=
    .of_continuous (continuous_const.mul
      (L.continuous.comp (table_continuous n A v a k)).abs).rexp
  have hh := hbound _ hf (table_support n A v a k F)
  simp only [F, abs_of_pos (Real.exp_pos _)] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ W'.positive.le)
  have hq := hout.two hν hy hB.le (fun i => hfrm _ (hw i))
  simp only [table, linear_signal z (n k)]
  exact hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Report
end
