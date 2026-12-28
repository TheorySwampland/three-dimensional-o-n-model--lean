module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Endpoint.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Endpoint.Tuple
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Cluster
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Distance.Information

/-! # Information bound for a retained tuple

Any embedding of the retained table uses the original noise coordinates.
All selected signals and velocities are read from the same spin endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Trim

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram

open Height.Endpoint
open NonGaussian Posterior ProbabilityTheory
open scoped ENNReal ProbabilityTheory

variable {I J : Type} [Fintype I] [Fintype J] {T : Grid.Table I} {U : Grid.Table J}
    {e : J ↪ I} {L : ℝ} {n : ℕ} {S : I × Fin 2 → Observable} {R : J × Fin 2 → Observable}

def keep (ν : Grid.Law) (e : J ↪ I) (hT : ∀ u, Measurable (R u)) :
    Kernel (Sample I) (SpinConfiguration 2) :=
  posteriorKernel (P := fun _ => ν) (Kernel.const _ ν.toMeasure)
    (fun _ => rfl) hT (preserving_restrict ν e).measurable

instance keep_markov (ν : Grid.Law) (e : J ↪ I) (hT : ∀ u, Measurable (R u)) :
    IsMarkovKernel (keep ν e hT) :=
  posterior_markov (P := fun _ => ν) (Kernel.const _ ν.toMeasure)
    (fun _ => rfl) hT (preserving_restrict ν e).measurable

def spinInformation (ν : Grid.Law) (e : J ↪ I)
    (hS : ∀ u, Measurable (S u)) (hT : ∀ u, Measurable (R u)) (B : Finset Site) : ℝ≥0∞ :=
  information (ν.toMeasure.prod (Grid.noise I)) (base ν hS) (keep ν e hT) B

omit [Fintype I] [Fintype J] in
theorem tuple_eq (h : Trim T U e L) (i : Fin n → J) (b : Fin n → Axis) :
    Cluster.tuple U.signal U.velocity i b =
      Cluster.tuple T.signal T.velocity (e ∘ i) b := by
  funext σ k c
  simp only [Cluster.tuple,record,h.signal,h.velocity,Function.comp_apply]

theorem variation_le (h : Trim T U e L) (ν : Grid.Law)
    (hS : ∀ u, Measurable (T.signal u)) (hV : ∀ j b a, Measurable (T.velocity j b a))
    (hT : ∀ u, Measurable (U.signal u)) (i : Fin n → J) (b : Fin n → Axis)
    {B : Finset Site} (hd : DependsOn (Cluster.tuple U.signal U.velocity i b) (B : Set Site))
    {E : ℝ} (hE : 0 ≤ E) (hI : spinInformation ν e hS hT B ≤ ENNReal.ofReal (E^2 / 2)) :
    variation T U e ν i b ≤ E := by
  let F := Cluster.tuple U.signal U.velocity i b
  have hm : Measurable F := by
    unfold F
    rw [h.tuple_eq]
    exact Cluster.measurable_tuple hS hV _ _
  have ha (x : Sample I) : (base ν hS).map F x =
      Cluster.joint ν T.signal T.velocity (observed T x) (e ∘ i) b := by
    rw [Kernel.map_apply _ hm]
    unfold F
    rw [h.tuple_eq]
    rfl
  have hb (x : Sample I) : (keep ν e hT).map F x =
      Cluster.joint ν U.signal U.velocity (observed U (restrict e x)) i b := by
    rw [Kernel.map_apply _ hm]
    rfl
  have : IsMarkovKernel ((base ν hS).map F) := Kernel.IsMarkovKernel.map _ hm
  have : IsMarkovKernel ((keep ν e hT).map F) := Kernel.IsMarkovKernel.map _ hm
  have hp := Height.Endpoint.project (ν.toMeasure.prod (Grid.noise I)) (base ν hS) (keep ν e hT) hm hd
  have hv := conditional_variation_le hE (hp.trans hI)
  simp only [ha,hb] at hv
  exact hv

theorem variation_squared (h : Trim T U e L) (ν : Grid.Law)
    (hS : ∀ u, Measurable (T.signal u)) (hV : ∀ j b a, Measurable (T.velocity j b a))
    (hT : ∀ u, Measurable (U.signal u)) (i : Fin n → J) (b : Fin n → Axis)
    {B : Finset Site} (hd : DependsOn (Cluster.tuple U.signal U.velocity i b) (B : Set Site)) :
    ENNReal.ofReal ((variation T U e ν i b)^2) ≤ 2 * spinInformation ν e hS hT B :=
  Height.Distance.square_le (integral_nonneg fun _ => tvDist_nonneg)
    (fun _ => variation_le h ν hS hV hT i b hd)

theorem variation_square_le (h : Trim T U e L) (ν : Grid.Law)
    (hS : ∀ u, Measurable (T.signal u)) (hV : ∀ j b a, Measurable (T.velocity j b a))
    (hT : ∀ u, Measurable (U.signal u)) (i : Fin n → J) (b : Fin n → Axis)
    {B : Finset Site} (hd : DependsOn (Cluster.tuple U.signal U.velocity i b) (B : Set Site)) :
    ENNReal.ofReal ((variation T U e ν i b)^2 / 2) ≤ spinInformation ν e hS hT B := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),ENNReal.ofReal_ofNat,
    ENNReal.div_le_iff (by norm_num) (by norm_num)]
  simpa only [mul_comm] using variation_squared h ν hS hV hT i b hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Trim
end
