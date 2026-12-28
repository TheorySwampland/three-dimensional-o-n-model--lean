module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Signal.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Signal.Envelope

/-!
# Vanishing of every fixed magnetic packet

The separated part is bounded by the uniform magnetic reading times
the total mass of its coefficients. On the remaining part, the square
estimate absorbs arbitrary changes of signs and of the coefficients.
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

open ContactGrid

variable {V : PointSource n} {p : ℕ → (Fin m → Site) → ℝ} {f : Fin m → RealTest}

def Covered (A : ℕ) (v : ℝ) (n : ℕ → ℕ) (f : Fin m → RealTest)
    (p : ℕ → (Fin m → Site) → ℝ) : Prop :=
  ∀ᶠ k in atTop, ∀ y ∈ tuples m (regionAt A v (n k)),
    |p k y| ≤ (mesh (n k)).val ^ (3*m) * magneticWeight f (position (mesh (n k)) ∘ y)

theorem Screen.separated (w : Screen ν A v V)
    (hi : V.Invisible ν (magneticTests z))
    (hn : Tendsto n atTop atTop) (hv : 0 < v) (l : Fin m → Fin 2)
    (r : ℕ) (hf : ∀ i, HasCompactSupport ⇑(f i)) (hf' : ∀ i x, 0 ≤ f i x)
    (hp : Covered A v n f p) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ k in atTop, let b := mesh (n k)
      |pairing ν (w.P k) (polynomial z b l (tuples m (regionAt A v (n k)))
        (fun y => p k y * pairMask m r (position b ∘ y)))| ≤ d := by
  have ha : Vanishing (mesh ∘ n) := mesh_vanishing.comp hn
  obtain ⟨B, hB, hb⟩ := weight_bound ha hf hf'
  have he := separated_quiet hi hn hv A l r (div_pos hd hB)
  filter_upwards [w.agrees, hp, he] with k hk hc hs b
  let Y := tuples m (regionAt A v (n k))
  let q := fun y => p k y * pairMask m r (position b ∘ y)
  have hy (y) (h : y ∈ Y) (i) : y i ∈ regionAt A v (n k) := Fintype.mem_piFinset.mp h i
  rw [hk _ (polynomial_bounded _ _ _ _ _) (polynomial_dependsOn z b l
    (fun y h _ => hy y h)), pairing_polynomial ν (V.bounded k)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hbound : (∑ y ∈ Y, |q y|) ≤ B := by
    refine le_trans (Finset.sum_le_sum fun y h => ?_) (hb k Y)
    have hh := pairMask_mem_Icc m r (position b ∘ y)
    dsimp only [q]
    rw [abs_mul, abs_of_nonneg hh.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hh.2).trans (hc y h)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right hbound (div_pos hd hB).le).trans_eq
    (mul_div_cancel₀ _ hB.ne'))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun y h => ?_
  rw [abs_mul]
  by_cases hz : pairMask m r (position b ∘ y) = 0
  · simp only [q, hz, mul_zero, abs_zero, zero_mul, le_refl]
  exact mul_le_mul_of_nonneg_left (hs y (hy y h) hz) (abs_nonneg _)

theorem Screen.polynomial_zero (w : Screen ν A v V)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hi : V.Invisible ν (magneticTests z))
    (hn : Tendsto n atTop atTop) (hv : 0 < v) (l : Fin m → Fin 2)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hf' : ∀ i x, 0 ≤ f i x)
    (hp : Covered A v n f p) :
    Tendsto (fun k => pairing ν (w.P k) (polynomial z (mesh (n k)) l
      (tuples m (regionAt A v (n k))) (p k))) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun d hd => ?_
  obtain ⟨r, hr⟩ := (w.near hν hS h hn l hf hf' (half_pos hd)).exists
  filter_upwards [w.separated hi hn hv l r hf hf' hp (half_pos hd), hr, hp] with k hs he hpk
  rw [Real.dist_eq, sub_zero, pairing_split ν (w.bounded k) _ _ _ _ _
    (fun y => pairMask m r (position (mesh (n k)) ∘ y))]
  exact (abs_add_le _ _).trans_lt ((add_lt_add_of_le_of_lt hs (he (p k) hpk)).trans_eq
    (add_halves d))

theorem Screen.packet_zero (w : Screen ν A v V)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hi : V.Invisible ν (magneticTests z))
    (hn : Tendsto n atTop atTop) (hv : 0 < v) (l : Fin m → Fin 2)
    {g : ℕ → Fin m → Site → ℝ} (hd : 0 ≤ D)
    (hg : ∀ᶠ k in atTop, ∀ i x, |g k i x| ≤ D) :
    Tendsto (fun k => pairing ν (w.P k) (packet z (mesh (n k)) l
      (fun _ => regionAt A v (n k)) (g k))) atTop (𝓝 0) := by
  obtain ⟨u, hu, hu', hmajor⟩ := smooth_majorant (extent A v) D hd
  simp_rw [packet_polynomial]
  refine w.polynomial_zero hν hS h hi hn hv l (f := fun _ => u)
    (fun _ => hu) (fun _ => hu') (p := fun k => packetCoeff (mesh (n k)) (g k)) ?_
  filter_upwards [hg, region_bounds hn hv A] with k hk hs y hy
  rw [packetCoeff_abs, packetCoeff, magneticWeight]
  exact mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ =>
      (hk i _).trans (hmajor _ (hs (y i) (Fintype.mem_piFinset.mp hy i)).2))
    (pow_nonneg (mesh (n k)).property.le _)

theorem Screen.powers (w : Screen ν A v V)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hi : V.Invisible ν (magneticTests z))
    (hn : Tendsto n atTop atTop) (hv : 0 < v) (hc : 0 < C)
    {a : ℕ → Fin m → Site → SpinSpace 2} (ha : Entries ν n v C a) :
    Powers ν w.P (table n A v a) := by
  intro L r
  obtain ⟨D, hD, hh⟩ := ha.bounded hν hS h hn hv hc L
  have he := tendsto_finsetSum (Finset.univ : Finset (Fin r → Fin 2)) fun l _ =>
    w.packet_zero hν hS h hi hn hv l
      (g := fun k i => rowWeight z (n k) (a k) L (l i)) hD.le
      (hh.mono fun k hk i => hk (l i))
  simp only [Finset.sum_const_zero] at he
  exact he.congr fun k => (integral_power ν (w.bounded k) z (n k) A (size v (n k))
    (a k) L r).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Report
end
