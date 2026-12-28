module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Meter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Extension

/-!
# Identification on magnetic configurations

The two subsequences used to identify a coefficient and realize its
unit representative can be chosen in succession. In particular, the
representative need not be selected uniformly in the initial observable.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Scaling NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

namespace Gap

open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
    {G : ScalarStressKernel 2 (Fin 2)} {T : Insertion}
    {c : Part} {n k : ℕ → ℕ} {Z Y : Local c n}

variable {p q A : ℝ}

/-- Magnetic limits of local fields in the chosen cubic type all lie
in the span of the given stress functional. -/
def Visible (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (G : ScalarStressKernel 2 (Fin 2)) (c : Part) (p : ℝ) : Prop :=
  ∀ n : ℕ → ℕ, Tendsto n atTop atTop → ∀ Z : Local c n, Z.Degree p →
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (a : ℝ), (Z.along hφ.tendsto_atTop).Presents ν z G a

/-- A unit representative of the stress functional with bounded cost
at physical radius one. -/
def Standard (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (G : ScalarStressKernel 2 (Fin 2)) (c : Part) (A : ℝ) : Prop :=
  ∀ n : ℕ → ℕ, Tendsto n atTop atTop →
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (Y : Local c (n ∘ φ)), Y.Degree 3 ∧
      (∀ᶠ j in atTop, prediction (Y.X j) (n (φ j)) ≤ A) ∧ Y.Presents ν z G 1

theorem Visible.mono (hv : Visible ν z G c p) (hq : q ≤ p) : Visible ν z G c q :=
  fun n hn Z hz => hv n hn Z (hz.mono hq)

theorem Visible.identified_of_ray (hv : Visible ν z G c p) (hr : Standard ν z G c A)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hc : ∀ {t : ℝ}, 0 < t → ContinuousAt (target G c ![0, 0]) (rayConfig c t))
    (hray : ∀ {t : ℝ}, 0 < t → t ^ 3 * probePrefactor Δ c *
      (target G c ![0, 0] (rayConfig c t) / K 2 ![0, 0] (rayConfig c t)) = -1) :
    Identified ν (magneticTests z) Δ c p A := by
  intro n hn Z hz k _ _ t ht hu
  obtain ⟨φ, hφ, a, ha⟩ := hv n hn Z hz
  obtain ⟨ψ, hψ, Y, hd, hA, hY⟩ := hr (n ∘ φ) (hn.comp hφ.tendsto_atTop)
  let θ := φ ∘ ψ
  have hθ : StrictMono θ := hφ.comp hψ
  have hm := hn.comp hθ.tendsto_atTop
  have hZ : (Z.along hθ.tendsto_atTop).Presents ν z G a := ha.along hψ.tendsto_atTop
  have hs := spinKernelLimit_of_conformal hν hS h 2
  have h₁ : Tendsto (fun j => ((n ∘ θ) j : ℝ) / (n ∘ θ) j) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hm.eventually (eventually_gt_atTop 0)] with j hj
    exact (div_self (Nat.cast_pos.mpr hj : (0 : ℝ) < _).ne').symm
  have hw := hZ.perturb hY (-a)
  rw [mul_one, add_neg_cancel] at hw
  refine ⟨θ, hθ, -a, Y, ?_, ?_, hd, hA, hw.invisible hν hS h hm⟩
  · exact hZ.read_limit_of_ray hm (hc zero_lt_one) (hray zero_lt_one)
      hs h.normalization zero_lt_one h₁
  · have ht' := zero_lt_one.trans_le ht.1
    exact hZ.read_limit_of_ray (k := k ∘ θ) hm (hc ht') (hray ht')
      hs h.normalization ht' (hu.comp hθ.tendsto_atTop)

theorem Visible.identified (hv : Visible ν z G c p) (hr : Standard ν z G c A)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hT : IsConformalStressTensor μ K Δ B G T) :
    Identified ν (magneticTests z) Δ c p A :=
  hv.identified_of_ray hr hν hS h
    (fun ht => target_continuousAt hT.conformal c _ (rayConfig_injective c ht))
    (fun ht => moving_normalization hT.threePoint h.normalization
      (one_half_pos.trans h.lower) c ht)


end Gap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
