module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Leg

/-! Window factors of a single magnetic word. Signed weights are retained
until the exterior comparison, which then replaces them by their
absolute values in one common color. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology InnerProductSpace ContDiff

namespace ContactGrid

variable {n : ℕ}

/-- A magnetic window in lattice coordinates, with the full field unit. -/
def window (z : Spacing → Spacing) (b : Spacing) (c : Fin 2)
    (Y : Finset Site) (g : Site → ℝ) : Observable :=
  fun σ => ∑ y ∈ Y, b.val ^ 3 * (z b).val * g y * (σ y).val c

/-- A finite product of separately weighted windows. -/
def packet (z : Spacing → Spacing) (b : Spacing) (l : Fin n → Fin 2)
    (Y : Fin n → Finset Site) (g : Fin n → Site → ℝ) : Observable :=
  fun σ => ∏ i, window z b (l i) (Y i) (g i) σ

/-- Coefficients when all magnetic lattice sites are expanded at once. -/
def packetCoeff (b : Spacing) (g : Fin n → Site → ℝ) (y : Fin n → Site) : ℝ :=
  b.val ^ (3*n) * ∏ i, g i (y i)

theorem packet_polynomial (z : Spacing → Spacing) (b : Spacing) (l : Fin n → Fin 2)
    (Y : Fin n → Finset Site) (g : Fin n → Site → ℝ) :
    packet z b l Y g = polynomial z b l (Fintype.piFinset Y) (packetCoeff b g) := by
  funext σ
  simp only [packet, window, Finset.prod_univ_sum, Finset.prod_mul_distrib, Fin.prod_const,
    polynomial, packetCoeff, spinWord, pow_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem packetCoeff_abs (b : Spacing) (g : Fin n → Site → ℝ) (y : Fin n → Site) :
    |packetCoeff b g y| = packetCoeff b (fun i v => |g i v|) y := by
  rw [packetCoeff, packetCoeff, abs_mul, abs_of_nonneg (pow_nonneg b.property.le _),
    Finset.abs_prod]

theorem packet_continuous (z : Spacing → Spacing) (b : Spacing) (l : Fin n → Fin 2)
    (Y : Fin n → Finset Site) (g : Fin n → Site → ℝ) : Continuous (packet z b l Y g) := by
  rw [packet_polynomial]
  exact polynomial_continuous _ _ _ _ _

theorem packet_bounded (z : Spacing → Spacing) (b : Spacing) (l : Fin n → Fin 2)
    (Y : Fin n → Finset Site) (g : Fin n → Site → ℝ) :
    IsBoundedObservable (packet z b l Y g) :=
  .of_continuous (packet_continuous z b l Y g)

theorem window_continuous (z : Spacing → Spacing) (b : Spacing) (c : Fin 2)
    (Y : Finset Site) (g : Site → ℝ) : Continuous (window z b c Y g) := by
  refine continuous_finsetSum _ fun y _ => continuous_const.mul ?_
  have hc : Continuous (fun σ : SpinConfiguration 2 => (σ y).val) :=
    continuous_subtypeVal.comp (continuous_apply _)
  exact (EuclideanSpace.proj c).continuous.comp hc

theorem packetCoeff_active {b : Spacing} {g : Fin n → Site → ℝ} {y : Fin n → Site}
    (h : packetCoeff b g y ≠ 0) (i : Fin n) : g i (y i) ≠ 0 :=
  Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp h).2 i (Finset.mem_univ i)

theorem packet_dependsOn (z : Spacing → Spacing) (b : Spacing) (l : Fin n → Fin 2)
    {Y : Fin n → Finset Site} {g : Fin n → Site → ℝ} {U : Set Site}
    (hu : ∀ i y, y ∈ Y i → g i y ≠ 0 → y ∈ U) : DependsOn (packet z b l Y g) U := by
  rw [packet_polynomial]
  exact polynomial_dependsOn _ _ _ fun y hy hq i =>
    hu i _ (Fintype.mem_piFinset.mp hy i) (packetCoeff_active hq i)

theorem packet_filter (z : Spacing → Spacing) (b : Spacing) (l : Fin n → Fin 2)
    (Y : Fin n → Finset Site) (g : Fin n → Site → ℝ)
    (p : Fin n → Site → Prop) [∀ i, DecidablePred (p i)]
    (hp : ∀ i y, y ∈ Y i → g i y ≠ 0 → p i y) :
    packet z b l Y g = packet z b l (fun i => (Y i).filter (p i)) g := by
  funext σ
  refine Finset.prod_congr rfl fun i _ => ?_
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun y hy hn => ?_
  have hz : g i y = 0 := by
    by_contra he
    exact hn (Finset.mem_filter.mpr ⟨hy, hp i y hy he⟩)
  rw [hz, mul_zero, zero_mul]

theorem window_sub (z : Spacing → Spacing) (b : Spacing) (c : Fin 2)
    (Y : Finset Site) (g h : Site → ℝ) :
    window z b c Y (g - h) = window z b c Y g - window z b c Y h := by
  funext σ
  simp only [window, Pi.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]

end ContactGrid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
