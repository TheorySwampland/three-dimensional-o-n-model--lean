module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Remainder

/-! The scale-independent estimate for the rescaled stress controls the
second absolute moment without an anomalous power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology ContDiff

namespace WardFlux.Single

open QFTInfra.CFT Stress.Geometry
open Critical.Interaction hiding radius
open Shear.Single (ordered ordered_spin splitting)
open Scaling NonGaussian Insertion.Wick QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
  {n j k : ℕ} {u x : Point 2} {y : Config 2 n} {A : Tensor}

variable {G : ScalarStressKernel 2 (Fin 2)}

theorem unit_coordinate {p : Point 2}
    (hx : x ∈ tsupport (fderiv ℝ (gate k p))) :
    ∃ u ∈ unitShell, p + width k • u = x := by
  let A := fun z : Point 2 => (2:ℝ)^k • (z - p)
  have hA : ContDiff ℝ ∞ A := by
    unfold A
    fun_prop
  refine ⟨A x, ?_, ?_⟩
  · by_contra hn
    have hz : fderiv ℝ (gate 0 0) =ᶠ[𝓝 (A x)] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp hn
    have he : gate k p = gate 0 0 ∘ A := funext (gate_rescale k p)
    apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
    filter_upwards [hz.comp_tendsto (hA.continuous.tendsto x)] with z h
    change fderiv ℝ (gate 0 0) (A z) = 0 at h
    rw [he, fderiv_comp z ((gate_smooth 0 0).differentiable (by simp) (A z))
      (hA.differentiable (by simp) z), h]
    rfl
  rw [show A x = (2:ℝ)^k • (x - p) by rfl, width,
    inv_smul_smul₀ (by positivity), add_sub_cancel]

def ScaledBound (G : ScalarStressKernel 2 (Fin 2)) : Prop :=
  ∀ {n : ℕ} (j : ℕ) (l : Fin n → Fin 2) (i : Fin n) (a b : Fin 3),
    ∃ C : ℝ, ∀ k, j ≤ k → ∀ y : Config 2 n, Apart j y →
      ∀ u ∈ unitShell, |scaledEntry G l y i a b k u| ≤ C

theorem ScaledBound.shell (hb : ScaledBound G) : HasShellBound G 0 := by
  intro m l i a b L hL hd
  obtain ⟨r,hr⟩ := (apart_eventually hL hd).exists
  obtain ⟨C,hC⟩ := hb r l i a b
  refine ⟨|C|, abs_nonneg C, ?_⟩
  filter_upwards [eventually_ge_atTop r] with k hk y hy x hx
  obtain ⟨u,hu,rfl⟩ := unit_coordinate hx
  have ht := (hC k hk y (hr y hy) u hu).trans (le_abs_self _)
  rw [scaledEntry, abs_mul, abs_of_pos (pow_pos (width_pos _) 3)] at ht
  rw [sub_zero, Real.rpow_neg (width_pos _).le,
    show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    ← div_eq_mul_inv, le_div_iff₀' (pow_pos (width_pos _) 3)]
  exact ht

theorem ScaledBound.quadratic (hb : ScaledBound G) : QuadraticLimit G :=
  hb.shell.quadraticLimit zero_lt_one

theorem ordered_quadratic (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (B : ℝ) (hv : Conserved K Δ B) : QuadraticLimit (ordered K Δ B) :=
  ScaledBound.quadratic (fun {_m} j l i a b => ordered_scaledEntry hν hS h B hv j l i a b)

end WardFlux.Single

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
