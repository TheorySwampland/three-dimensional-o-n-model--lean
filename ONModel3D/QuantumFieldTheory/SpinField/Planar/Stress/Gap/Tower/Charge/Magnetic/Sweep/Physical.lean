module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Sweep.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Realize.Near

/-!
# The scheduled stress at the center of a rotation contour

One half of a symmetric pair of matrix units is an admissible unit test
even on the diagonal. The doubled cell weights recover the action on the
original unscaled tensor label.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Magnetic

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_vanishing)
open Shell.Visitor (Schedule physical width Compatible)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B C : ℝ}
    {n : ℕ → ℕ} {R : ℕ → ℕ+} {m : ℕ} {u t : ℝ} {q : Fin 3 × Fin 3}

namespace Sweep

open Visitor (unitShell)
open Visitor.Global (window)
open WardFlux.Single (Killing)

variable {ι : Type} {Y : ι → PointSource n} {H : PointSource.Collection ι}
    {σ : Fin 2 → ι} {κ τ : Fin 3 × Fin 3 → ι} {y : ι} {A : Point 2 → Tensor}
    {V : Point 2 → Point 2} {g : Point 2 → ℝ} {r δ : ℝ}

def test (q : Face) : Tensor := (1/2:ℝ) • Insertion.pair q

theorem unit (q : Face) : Shell.Visitor.UnitTest (test q) := by
  refine ⟨(Insertion.pair_symm q).smul _, ?_⟩
  intro a b
  simp only [test, Insertion.pair, Matrix.smul_apply, Matrix.add_apply, Matrix.single_apply,
    smul_eq_mul]
  split_ifs <;> norm_num

theorem triple_label (ν : ProbabilityMeasure (SpinConfiguration 2)) (Y : ι → PointSource n)
    (κ : Face → ι) (i y : ι) (j : ℕ) :
    triple ν Y κ y j ((Y i).X j) =
      channel ν Y κ ![i,y] j ![0,remote (n j)] := by
  funext a b x
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  dsimp only
  rw [Fin.prod_univ_three, mul_comm ((Y i).X j _)]
  rfl

theorem centers (hn : Tendsto n atTop atTop) :
    Tendsto (fun j => position (mesh (n j)) ∘ ![0,remote (n j)]) atTop (𝓝 exterior) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  fin_cases i
  · change Tendsto (fun j => position (mesh (n j)) 0) atTop (𝓝 0)
    exact tendsto_const_nhds.congr fun _ => by funext i; simp [position]
  exact remote_limit hn

theorem test_limit (hn : Tendsto n atTop atTop) (hj : PointSource.Joint ν Y H)
    (hr : 0 < r) (hr' : r < 1/16) (hd : ∀ c, (Y (κ c)).Degree 3)
    (hV : ContDiff ℝ ∞ V) (hv : ∀ t : ℝ, 0 < t → ∀ x, V (t • x) = t • V x)
    (hs : Schedule Δ B z (mesh ∘ n) R C)
    (hτ : ∀ q, (Y (τ q)).X = (PointSource.stress hn hs (Insertion.pair q)).X)
    (q : Face) (y : ι) :
    Tendsto (fun j =>
      (grid hn hr hr' hd (Charge.weight_continuous hV.continuous).continuousOn).integral ν
        (Y y) j ((PointSource.stress hn hs (test q)).X j)) atTop
      (𝓝 (charge H κ ![τ q,y] exterior V (window 0 hr))) := by
  have hl := word_limit hn hj hr hV hv κ ![τ q,y] (x := fun j => ![0,remote (n j)])
    (centers hn) (clear hr hr')
  refine hl.congr fun j => ?_
  rw [← triple_label, hτ]
  simp only [PointSource.stress, test, Visitor.physical_smul]
  exact (integral_half ..).symm

end Sweep

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Magnetic
end
