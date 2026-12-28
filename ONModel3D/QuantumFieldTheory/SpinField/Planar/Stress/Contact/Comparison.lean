module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Regular.Mixed
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.LocalPair

/-! Uniform comparison of a local insertion against a product of windows.
Each leg retains its own amplitude and physical scale. The geometric
constraints are imposed only on sites with nonzero weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology InnerProductSpace ContDiff

open Critical.Interaction (Kernel)
open QFTInfra.Field.CorrelationFunction
open NonGaussian

namespace ContactGrid

variable {n : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {J : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ} {a : ℕ → Spacing}
    {D : Calibration} {W : Part → Width} {b : Spacing}

open WallGate (Cost)

variable {X : Observable} {R d L : ℝ} {x : Site} {Y : Fin n → Finset Site}
    {g : Fin n → Site → ℝ} {u A : Fin n → ℝ}

/-- Physical scales and amplitudes of the windows in a magnetic word. -/
structure Envelope (b : Spacing) (R : ℝ) (x : Site) (Y : Fin n → Finset Site)
    (g : Fin n → Site → ℝ) (u A : Fin n → ℝ) : Prop where
  lower : ∀ i, b.val ≤ u i
  upper : ∀ i, u i ≤ 1
  nonneg : ∀ i, 0 ≤ A i
  size : ∀ i y, y ∈ Y i → |g i y| ≤ A i
  support : ∀ i y, y ∈ Y i → g i y ≠ 0 → b.val * ‖y - x‖ ≤ R * u i

/-- Cost of these windows in the bounds for signed moments. -/
def windowCost (d : ℝ) (u A : Fin n → ℝ) : ℝ :=
  ∏ i, A i * u i ^ (3 - d)

theorem Envelope.cost_nonneg (h : Envelope b R x Y g u A) (d : ℝ) :
    0 ≤ windowCost d u A :=
  Finset.prod_nonneg fun i _ =>
    mul_nonneg (h.nonneg i) (Real.rpow_nonneg (b.property.le.trans (h.lower i)) _)

def PacketSquare (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (n : ℕ) (b : Spacing) (R d L : ℝ) : Prop :=
  ∀ (x : Site) (Y : Fin n → Finset Site) (g : Fin n → Site → ℝ) (l : Fin n → Fin 2)
    (u A : Fin n → ℝ), Envelope b R x Y g u A →
      (∫ σ, (packet z b l Y g σ) ^ 2 ∂ν.toMeasure) ≤ L * windowCost d u A ^ 2

theorem packet_square (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M J K Δ) (n : ℕ)
    (hd : Δ < d) (hd' : d < 1) (hR : 0 < R) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ b : Spacing in atBot, PacketSquare ν z n b R d L := by
  obtain ⟨L, hL, he⟩ := small_window_mixed_bound hν hS h n hd hd' hR
  refine ⟨L, hL, ?_⟩
  filter_upwards [he] with b hb x Y g l u A ha
  rw [packet_filter z b l Y g (fun i v => g i v ≠ 0) (fun _ _ _ h => h)]
  have hi := hb u x (fun i => (Y i).filter (fun v => g i v ≠ 0)) g l A
    ha.lower ha.upper ha.nonneg
    (fun i y hy => ha.size i y (Finset.mem_filter.mp hy).1)
    (fun i y hy => ha.support i y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2)
  simp only [sq_abs] at hi
  exact hi

theorem Envelope.abs (h : Envelope b R x Y g u A) :
    Envelope b R x Y (fun i y => |g i y|) u A :=
  ⟨h.lower, h.upper, h.nonneg, fun i y hy => by simpa using h.size i y hy,
    fun i y hy hg => h.support i y hy (abs_ne_zero.mp hg)⟩

/-- All contributing sites are outside the comparison wall. -/
def Beyond (r : ℕ) (x : Site) (Y : Fin n → Finset Site) (g : Fin n → Site → ℝ) : Prop :=
  ∀ i y, y ∈ Y i → g i y ≠ 0 → y - x ∉ box (8*r)

theorem exterior_packet (hν : IsFreeBoundaryState betaChi ν)
    {r : ℕ} {C H U : ℝ} (hr : 0 < r) (hC : 0 < C) (hH : 0 < H)
    (hc : Cost betaChi (box (4*r)) (box r) (cubeWall (4*r)) C)
    (he : ∀ m : ℕ, 8*r ≤ m →
      Cost betaChi (box m \ box (4*r)) (box m \ box (8*r)) (cubeWall (4*r+1)) H)
    (hL : 0 < L) (hsq : PacketSquare ν z n b R d L)
    (hX : IsBoundedObservable X) (hs : DependsOn X (box r : Set Site))
    (hU : 0 ≤ U) (hu : prediction X r ≤ U)
    (hy : Envelope b R x Y g u A) (hf : Beyond r x Y g) (l : Fin n → Fin 2) :
    |packetMoment ν X z b l x Y g| ≤ C * H * Real.sqrt L * U * windowCost d u A := by
  have h₁ := exterior_polynomial hν hr hC hH hc he hX hs hu (x := x)
    (Y := Fintype.piFinset Y) (q := packetCoeff b g)
    (fun y hmem hq i => hf i (y i) (Fintype.mem_piFinset.mp hmem i)
      (packetCoeff_active hq i)) z b l
  simp only [packetCoeff_abs, ← packet_polynomial] at h₁
  have h₂ := hsq x Y _ (fun _ => 0) u A hy.abs
  have hp := hy.cost_nonneg d
  refine (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp ?_
  rw [sq_abs]
  refine (h₁.trans (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _))).trans_eq ?_
  simp only [mul_pow, Real.sq_sqrt hL.le]
  ring

/-- Comparison without a separation condition, in terms of a second moment. -/
theorem PacketSquare.cauchy (hsq : PacketSquare ν z n b R d L) (hL : 0 < L)
    {U : ℝ} (hU : 0 ≤ U) (hi : Integrable (fun σ => X σ ^ 2) ν.toMeasure)
    (hu : (∫ σ, X σ ^ 2 ∂ν.toMeasure) ≤ U ^ 2) (hy : Envelope b R x Y g u A)
    (l : Fin n → Fin 2) :
    |∫ σ, X σ * packet z b l Y g σ ∂ν.toMeasure| ≤ U * (Real.sqrt L * windowCost d u A) := by
  have hi' : Integrable (fun σ => packet z b l Y g σ ^ 2) ν.toMeasure :=
    ((packet_continuous z b l Y g).pow 2).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  refine (OrderedPhase.Wick.abs_integral_mul_le_sqrt hi hi').trans ?_
  have hq := Real.sqrt_le_sqrt (hsq x Y g l u A hy)
  rw [Real.sqrt_mul hL.le, Real.sqrt_sq (hy.cost_nonneg d)] at hq
  have hr := Real.sqrt_le_sqrt hu
  rw [Real.sqrt_sq hU] at hr
  exact mul_le_mul hr hq (Real.sqrt_nonneg _) hU

def PacketComparison (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (n : ℕ) (b : Spacing) (R d C : ℝ) (r₀ : ℕ) : Prop :=
  ∀ (r : ℕ), r₀ ≤ r → ∀ (X : Observable), IsBoundedObservable X →
    DependsOn X (box r : Set Site) →
    ∀ (x : Site) (Y : Fin n → Finset Site) (g : Fin n → Site → ℝ) (l : Fin n → Fin 2)
      (u A : Fin n → ℝ), Envelope b R x Y g u A → Beyond r x Y g →
      |packetMoment ν X z b l x Y g| ≤ C * prediction X r * windowCost d u A

/-- Only the lattice costs fix the starting radius. -/
theorem comparison_uniform (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M J K Δ)
    (hc : ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℕ in atTop,
      Cost betaChi (box (4*r)) (box r) (cubeWall (4*r)) C)
    (he : ∃ H : ℝ, 0 < H ∧ ∀ᶠ r : ℕ in atTop, ∀ m : ℕ, 8*r ≤ m →
      Cost betaChi (box m \ box (4*r)) (box m \ box (8*r)) (cubeWall (4*r+1)) H)
    (n : ℕ) {d : ℝ} (hd : Δ < d) (hd' : d < 1) :
    ∃ r₀ : ℕ, ∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 < C ∧ ∀ᶠ b : Spacing in atBot,
      PacketComparison ν z n b R d C r₀ := by
  obtain ⟨C, hC, hc⟩ := hc
  obtain ⟨H, hH, he⟩ := he
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.1 ((eventually_gt_atTop 0).and (hc.and he))
  refine ⟨r₀, ?_⟩
  intro R hR
  obtain ⟨L, hL, hh⟩ := packet_square hν hS h n hd hd' hR
  refine ⟨C * H * Real.sqrt L, by positivity, ?_⟩
  filter_upwards [hh] with b hb r hr X hX hs x Y g l u A hy hf
  obtain ⟨hr', hc', he'⟩ := hr₀ r hr
  exact exterior_packet hν hr' hC hH hc' he' hL hb hX hs (prediction_nonneg X r)
    le_rfl hy hf l

theorem packet_comparison (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M J K Δ)
    (hc : ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℕ in atTop,
      Cost betaChi (box (4*r)) (box r) (cubeWall (4*r)) C)
    (he : ∃ H : ℝ, 0 < H ∧ ∀ᶠ r : ℕ in atTop, ∀ m : ℕ, 8*r ≤ m →
      Cost betaChi (box m \ box (4*r)) (box m \ box (8*r)) (cubeWall (4*r+1)) H)
    (n : ℕ) (hd : Δ < d) (hd' : d < 1) (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∃ r₀ : ℕ, ∀ᶠ b : Spacing in atBot, PacketComparison ν z n b R d C r₀ := by
  obtain ⟨r₀, hr₀⟩ := comparison_uniform hν hS h hc he n hd hd'
  obtain ⟨C, hC, hs⟩ := hr₀ R hR
  exact ⟨C, hC, r₀, hs⟩

end ContactGrid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
