module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Fourth

/-! An invisible point has zero correlation with every separated
magnetic word at its own mesh, for all choices of the magnetic labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

namespace Fade

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}
    {n : ℕ → ℕ} {m : ℕ} {ι : Type} {τ : Fin 3 × Fin 3 → ι}
    {σ : Fin 2 → ι} {Y : ι → PointSource n} {H : PointSource.Collection ι}
    {i : ι} {y : Config 2 m}

theorem product_pairing (hσ : ∀ c, (Y (σ c)).X = (PointSource.spin z n c).X)
    (l : Fin m → Fin 2) (x : Fin m → Site) (X : Observable) (j : ℕ) :
    Transfer.productWord ν (Fin.cons X (fun a => (Y ((σ ∘ l) a)).X j))
      (Fin.cons 0 x) = pairing ν X (spinWord z (mesh (n j)) l x) := by
  rw [Transfer.productWord, pairing]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  dsimp only
  rw [Fin.prod_univ_succ]
  have hz : QFTInfra.LatticeMaximalCorrelation.translate 0 ξ = ξ := by
    funext u
    simp [QFTInfra.LatticeMaximalCorrelation.translate]
  simp [spinWord,hσ,PointSource.spin,hz,QFTInfra.LatticeMaximalCorrelation.translate]

theorem centered (hn : Tendsto n atTop atTop) (hH : PointSource.Joint ν Y H)
    (hσ : ∀ c, (Y (σ c)).X = (PointSource.spin z n c).X)
    (hi : (Y i).Invisible ν (magneticTests z)) (l : Fin m → Fin 2)
    (hy : Function.Injective (withCenter y)) :
    H (m+1) (Fin.cons i (σ ∘ l)) (withCenter y) = 0 := by
  let x := fun j => Stencil.site (mesh (n j)) ∘ y
  have hx : Tendsto (fun j => position (mesh (n j)) ∘ x j) atTop (𝓝 y) :=
    Compact.representatives (mesh_vanishing.comp hn) y
  have hc : Tendsto (fun j => position (mesh (n j)) ∘ Fin.cons (0 : Site) (x j))
      atTop (𝓝 (withCenter y)) := by
    refine tendsto_pi_nhds.mpr fun a => ?_
    cases a using Fin.cases
    · have hz (j : ℕ) : position (mesh (n j)) (0 : Site) = 0 := by
        funext k
        simp [position]
      simp only [withCenter, Function.comp_apply, Fin.cons_zero, hz, tendsto_const_nhds]
    · rename_i a
      simpa only [withCenter,Function.comp_apply,Fin.cons_succ] using
        (tendsto_pi_nhds.mp hx a)
  obtain ⟨J,hJ,hu⟩ := ((eventually_ge_atTop (max 1 m)).and (eventually_band hx hy)).exists
  have hJ' : 1 ≤ J := le_trans (le_max_left _ _) hJ
  have hu' : m ≤ J := le_trans (le_max_right _ _) hJ
  refine tendsto_nhds_unique
    (hH.tendsto (Fin.cons i (σ ∘ l)) (x := fun j => Fin.cons 0 (x j)) hy hc)
    (Metric.tendsto_nhds.mpr fun d hd => ?_)
  filter_upwards [hu,hi J _ (half_pos hd)] with j hj hq
  have he : (fun k => (Y ((Fin.cons i (σ ∘ l) : Fin (m+1) → ι) k)).X j) =
      (Fin.cons ((Y i).X j) (fun a => (Y ((σ ∘ l) a)).X j) : Fin (m+1) → Observable) := by
    funext a
    cases a using Fin.cases <;> simp
  rw [PointSource.reading,he,product_pairing hσ,Real.dist_eq,sub_zero]
  have hle : n j ≤ J * n j := Nat.le_mul_of_pos_left _ hJ'
  exact lt_of_le_of_lt (hq J le_rfl (n j) hle hle _
    ⟨m,hu',l,x j,hj,rfl⟩) (half_lt_self hd)

end Fade

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge
end
