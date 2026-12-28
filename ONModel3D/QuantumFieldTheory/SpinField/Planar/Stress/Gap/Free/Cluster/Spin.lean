module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Cluster.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Parity

/-!
# The price and expectation of an entire magnetic group

Each spin has a prediction bound with the same constant at every fixed
positive radius. The expectation in the common extraction is the original
magnetic kernel.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Reading

open Filter MeasureTheory
open Critical NonGaussian Scaling QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_vanishing)
open Tier (Space basis)
open scoped Topology InnerProductSpace ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {m k : ℕ} {ι E : Type} {ρ : E → ι} {σ : Fin 2 → ι}
    {Y : ι → PointSource n} {H : PointSource.Collection ι} {l : Fin m → Fin 2}
    {x y : E} {a : Fin m → Space} {Δ : ℝ}
    {S : LatticeFamily} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2}

namespace Cluster

variable {d : ℝ} {v : Config 2 m}

theorem fixed_price (ht : Current.BoundedTwist) (hn : Tendsto n atTop atTop)
    {b : Fin m → ι} (hd : ∀ i, ∃ p, (Y (b i)).Degree p) (hu : 0 < d) :
    ∃ U : ℝ, 0 < U ∧ Price Y b d U := by
  choose p hp using hd
  choose C hC hc using fun i => (hp i).bounded_at_radius hn ht hu (PointSource.fraction_limit hn hu)
  refine ⟨∏ i, C i, Finset.prod_pos (fun i _ => hC i),?_⟩
  filter_upwards [eventually_all.mpr hc] with j hj
  exact Finset.prod_le_prod₀ (fun _ _ => prediction_nonneg ..) (fun i _ => hj i)

theorem spin_price (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hσ : ∀ c, (Y (σ c)).X = (PointSource.spin z n c).X) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ} (l : Fin m → Fin 2) (d : ℝ), 0 < d →
      Price Y (σ ∘ l) d ((C*d^(-Δ))^m) := by
  obtain ⟨C,hC,hb⟩ := PointSource.spin_power hν hS h ht
  refine ⟨C,hC,?_⟩
  intro m l d hd
  filter_upwards [eventually_all.mpr fun i => hb hn (l i) (d+1) d hd (lt_add_one d)] with j hj
  simp only [Function.comp_apply, hσ]
  exact (Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => prediction_nonneg ..)
    (g := fun _ => C*d^(-Δ)) (fun i _ => hj i)).trans_eq (by simp)

theorem spin (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hn : Tendsto n atTop atTop) (hH : PointSource.Joint ν Y H)
    (hσ : ∀ c, (Y (σ c)).X = (PointSource.spin z n c).X)
    (l : Fin m → Fin 2) (hv : Function.Injective v) :
    H m (σ ∘ l) v = K m l v := by
  have ha := mesh_vanishing.comp hn
  have hx : Tendsto (fun j => position (mesh (n j)) ∘ grid n v j) atTop (𝓝 v) :=
    Compact.representatives ha v
  have hk := spinKernelLimit_of_conformal hν hS h m l _ hv _ ha _ hx
  refine tendsto_nhds_unique (hH.tendsto (σ ∘ l) (x := grid n v) hv hx)
    (hk.congr fun j => ?_)
  simp only [spinMoment, ← integral_const_mul, PointSource.reading, Transfer.productWord,
    Function.comp_apply, hσ, PointSource.spin, QFTInfra.LatticeMaximalCorrelation.translate,
    add_zero, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem one_zero (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hn : Tendsto n atTop atTop) (hH : PointSource.Joint ν Y H)
    (hσ : ∀ c, (Y (σ c)).X = (PointSource.spin z n c).X)
    (c : Fin 2) (w : Point 2) :
    H 1 (σ ∘ ![c]) ![w] = 0 := by
  have hi : Function.Injective (![w] : Config 2 1) := Function.injective_of_subsingleton _
  rw [spin hν hS h hn hH hσ ![c] hi]
  exact Color.kernel_odd h.internal h.reconstruction.1 h.separated _ odd_one _ hi

end Cluster

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Reading
end
