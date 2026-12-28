module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Signal.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Window

/-!
# Linear forms on the report table

Every real linear combination is a sum of two scalar magnetic windows
in the ordinary lattice field unit. Its n-th power is a finite sum over
the color choices of packets of n such windows.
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

variable {a : ℕ → Fin m → Site → SpinSpace 2}

/-- The actual region where the report uses magnetic coordinates. -/
def regionAt (A : ℕ) (v : ℝ) (n : ℕ) : Finset Site := window A (size v n)

/-- The uniform coefficient restriction at each radius. -/
def Entries (ν : ProbabilityMeasure (SpinConfiguration 2)) (n : ℕ → ℕ)
    (v C : ℝ) (a : ℕ → Fin m → Site → SpinSpace 2) : Prop :=
  ∀ j i x, ‖a j i x‖ ≤ C / unit ν (size v (n j))

def rowWeight (z : Spacing → Spacing) (n : ℕ) (a : Fin m → Site → SpinSpace 2)
    (L : StrongDual ℝ (Fin m → ℝ)) (i : Fin 2) (x : Site) : ℝ :=
  L (fun j => a j x i) / scale z n

theorem Entries.bounded (ha : Entries ν n v C a)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hn : Tendsto n atTop atTop) (hv : 0 < v) (hc : 0 < C)
    (L : StrongDual ℝ (Fin m → ℝ)) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ k in atTop, ∀ i x, |rowWeight z (n k) (a k) L i x| ≤ D := by
  obtain ⟨B, hB, hb⟩ := unit_bound hν hS h hn hv
  refine ⟨‖L‖ * C * B + 1, by positivity, ?_⟩
  filter_upwards [hb] with k hk i x
  have ht : ‖fun j => a k j x i‖ ≤ C / unit ν (size v (n k)) := by
    have hp : 0 ≤ unit ν (size v (n k)) := Real.sqrt_nonneg _
    exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j =>
      (PiLp.norm_apply_le (a k j x) i).trans (ha k j x)
  have hp := scale_pos z (n k)
  rw [rowWeight, abs_div, abs_of_pos hp, div_le_iff₀ hp, ← Real.norm_eq_abs]
  refine (L.le_opNorm _).trans ((mul_le_mul_of_nonneg_left ht (norm_nonneg L)).trans ?_)
  rw [div_eq_mul_inv]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk hc.le)
    (norm_nonneg L)).trans ?_
  rw [← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hp.le

def scalar (Y : Finset Site) (c : Site → ℝ) (i : Fin 2) : Observable :=
  fun σ => ∑ x ∈ Y, c x * (σ x).val i

theorem scalar_continuous (Y : Finset Site) (c : Site → ℝ) (i : Fin 2) :
    Continuous (scalar Y c i) := by
  refine continuous_finsetSum _ fun x _ => continuous_const.mul ?_
  exact (EuclideanSpace.proj i).continuous.comp (continuous_apply x).subtypeVal

theorem linear_signal (z : Spacing → Spacing) (n A s : ℕ)
    (a : Fin m → Site → SpinSpace 2) (L : StrongDual ℝ (Fin m → ℝ))
    (σ : SpinConfiguration 2) :
    L (signal A s a σ) =
      ∑ i : Fin 2, ContactGrid.window z (mesh n) i (window A s) (rowWeight z n a L i) σ := by
  have he : signal A s a σ =
      ∑ i : Fin 2, ∑ x ∈ window A s, (σ x).val i • (fun j => a j x i) := by
    funext j
    simp only [signal, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [star_trivial]
    rfl
  rw [he]
  simp only [map_sum, map_smul, smul_eq_mul, ContactGrid.window]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
  change (σ x).val i * L _ = scale z n * rowWeight z n a L i x * _
  rw [rowWeight, mul_div_cancel₀ _ (scale_pos z n).ne', mul_comm]

theorem linear_power (z : Spacing → Spacing) (n A s : ℕ)
    (a : Fin m → Site → SpinSpace 2) (L : StrongDual ℝ (Fin m → ℝ))
    (σ : SpinConfiguration 2) (r : ℕ) :
    L (signal A s a σ) ^ r =
      ∑ l : Fin r → Fin 2, ContactGrid.packet z (mesh n) l (fun _ => window A s)
        (fun i => rowWeight z n a L (l i)) σ := by
  rw [linear_signal z n, ← Fin.prod_const]
  simp only [Fintype.prod_sum, ContactGrid.packet]

theorem integral_power (ν : ProbabilityMeasure (SpinConfiguration 2)) (hX : IsBoundedObservable X)
    (z : Spacing → Spacing) (n A s : ℕ) (a : Fin m → Site → SpinSpace 2)
    (L : StrongDual ℝ (Fin m → ℝ)) (r : ℕ) :
    (∫ σ, X σ * L (signal A s a σ) ^ r ∂ν.toMeasure) =
      ∑ l : Fin r → Fin 2, pairing ν X (ContactGrid.packet z (mesh n) l (fun _ => window A s)
        (fun i => rowWeight z n a L (l i))) := by
  simp only [linear_power z n A s a L, Finset.mul_sum, pairing]
  exact integral_finsetSum _ fun l _ =>
    (hX.mul (ContactGrid.packet_bounded _ _ _ _ _)).integrable _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Report
end
