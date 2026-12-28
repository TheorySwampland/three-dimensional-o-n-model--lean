module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Cell

/-!
# The functional is the limit along moving sites

The change of the pairing at one index is bounded by the displacement of
the sites. All letters are treated together, and the bound holds for
every pair of nearby configurations at the same index.

-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector

open Critical NonGaussian MeasureTheory Filter
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Odd
open Shell (mirror mirror_nonneg)
open StatisticalMechanics.PhaseDiagram (rotateConfig)
open QFTInfra.LatticeMaximalCorrelation (shift axisReflection)
open Displacement.Fold (both pair side window scale top offset M skew)
open Displacement.Posterior (Local)
open Displacement.Report.Projection (turn)
open scoped Topology

open Critical.Interaction hiding radius
open Scaling
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction QFTInfra.Foundation
open Stress (position)
open Stress.Fixed.Construction.Response (mesh mesh_val)
open Stress.Fixed.Gap.Screen.Flow (BoundedPrediction)
open Lattice.Bound (Base)
open Scaling.Collision (cell)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {F : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {m a b : ℕ}
  {η ρ δ : ℝ} {r h : ℕ → ℕ} {A : ℕ → ℝ}

/-- One reading at one index, on the first cube around a word. -/
theorem Extremal.ratio_extent (he : Extremal ν a b η r h A)
    (hν : IsFreeBoundaryState betaChi ν) (ht : BoundedTwist) (hρ : 0 ≤ ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop, ∀ X : Observable, IsBoundedObservable X →
      DependsOn X (box (extent ρ (r j)) : Set Site) →
        |ratio ν a b r h (fun _ => X) j| ≤ C * prediction X (extent ρ (r j)) := by
  obtain ⟨C, hC, hc⟩ := he.pairing hν ht
  refine ⟨C * (ρ + 3) ^ 2, by positivity, ?_⟩
  filter_upwards [hc, eventually_ge_atTop (⌈8 * (ρ + 3)⌉₊ + 1)] with j hj hjr X hX hs
  have hrj := he.large j
  have hd := he.distant j
  have hr₁ : 1 ≤ r j := by omega
  have hr₀ : (0 : ℝ) < r j := by exact_mod_cast hr₁
  have hext := extent_le hρ hr₁
  have hlow : r j < extent ρ (r j) := by
    have h₁ := Nat.le_ceil ((ρ + 1) * r j)
    have h₂ : (r j : ℝ) ≤ (ρ + 1) * r j := le_mul_of_one_le_left hr₀.le (by linarith)
    have h₃ : r j ≤ ⌈(ρ + 1) * r j⌉₊ := by exact_mod_cast h₂.trans h₁
    exact Nat.lt_succ_of_le h₃
  have hhigh : 8 * extent ρ (r j) < h j := by
    have h₁ : 8 * (ρ + 3) < j := by
      have h₂ := Nat.le_ceil (8 * (ρ + 3))
      have h₃ : ((⌈8 * (ρ + 3)⌉₊ : ℕ) : ℝ) + 1 ≤ j := by exact_mod_cast hjr
      linarith only [h₂, h₃]
    have h₂ : (8 : ℝ) * extent ρ (r j) < j * r j := by
      calc
        _ ≤ 8 * ((ρ + 3) * r j) := mul_le_mul_of_nonneg_left hext (by norm_num)
        _ = 8 * (ρ + 3) * r j := by ring
        _ < _ := mul_lt_mul_of_pos_right h₁ hr₀
    have h₃ : 8 * extent ρ (r j) < j * r j := by exact_mod_cast h₂
    omega
  have hp := hj _ hlow hhigh X hX hs
  have ha := he.amount_pos j
  rw [ratio, abs_div, abs_of_pos (pow_pos ha 2), div_le_iff₀ (pow_pos ha 2)]
  refine hp.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC.le) (prediction_nonneg _ _)
  exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hr₀).mpr hext) 2

theorem ratio_sub (ν : ProbabilityMeasure (SpinConfiguration 2)) (a b : ℕ) (r h : ℕ → ℕ)
    {X Y : Observable} (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y) (j : ℕ) :
    ratio ν a b r h (fun _ => X - Y) j =
      ratio ν a b r h (fun _ => X) j - ratio ν a b r h (fun _ => Y) j := by
  have hF := far_bounded ν a b (r j) (h j)
  rw [ratio, ratio, ratio, ← sub_div]
  congr 1
  rw [← integral_sub ((hX.mul hF).integrable ν) ((hY.mul hF).integrable ν)]
  exact integral_congr_ae (.of_forall fun σ => sub_mul _ _ _)

/-- Equicontinuity of the pairing, with a rate. -/
theorem Extremal.ratio_change (he : Extremal ν a b η r h A)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : IsConformalScalingLimit ν S z μ F W K Δ) (ht : BoundedTwist)
    (hp : BoundedPrediction) (m : ℕ) (hρ : 0 ≤ ρ) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ C ω : ℝ, 0 < C ∧ 0 < ω ∧ ∀ᶠ j in atTop, ∀ (l : Fin m → Base) (y y' : Fin m → Site),
      Spread ρ δ (r j) y → ∀ L : ℕ, 1 ≤ L → (L : ℝ) ≤ ω * r j → (∀ i, y' i - y i ∈ box L) →
        |ratio ν a b r h (fun _ => letters z (r j) l y') j -
          ratio ν a b r h (fun _ => letters z (r j) l y) j| ≤ C * (L / r j) := by
  obtain ⟨C, ω, hC, hω, hc⟩ := letters_change (ρ := ρ) hν hS hl ht hp m hδ hδ'
  obtain ⟨D, hD, hd⟩ := he.ratio_extent (ρ := ρ) hν ht hρ
  refine ⟨D * C, ω, by positivity, hω, ?_⟩
  filter_upwards [he.radii.eventually hc, hd] with j h₁ h₂ l y y' hy L hL hLω hyy
  obtain ⟨h₃, h₄⟩ := h₁ l y y' hy L hL hLω hyy
  have hb := letters_bounded z (r j) l
  rw [← ratio_sub ν a b r h (hb y') (hb y)]
  refine (h₂ _ ((hb y').sub (hb y)) h₃).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h₄ hD.le

/-- Small cubes around separated sites, inside the first cube. -/
theorem small_cube (hδ : 0 < δ) (hδ' : δ ≤ 1) {n : ℕ} (hn : 80 ≤ δ * n) :
    ∃ q : ℕ, 0 < q ∧ q ≤ n ∧ δ * n / 80 ≤ q ∧ ∀ y : Fin m → Site, Spread ρ δ n y →
      Gap.Compact.ApartAt y (fun _ => q) ∧
        ∀ i, StatisticalMechanics.move (y i) (box (4 * q)) ⊆ box (extent ρ n - 1) := by
  have hn₀ : (0 : ℝ) < n := by
    by_contra hc
    nlinarith only [hc, hn, hδ]
  let q := ⌊δ * n / 40⌋₊
  have hqu : (q : ℝ) ≤ δ * n / 40 := Nat.floor_le (by positivity)
  have hql : δ * n / 80 ≤ q := by
    have := Nat.lt_floor_add_one (δ * n / 40)
    change δ * n / 40 < (q : ℝ) + 1 at this
    linarith only [this, hn]
  have hq₀ : (0 : ℝ) < q := by linarith only [hql, hn]
  refine ⟨q, by exact_mod_cast hq₀, ?_, hql, fun y hy => ⟨fun i k hik => ?_, fun i => ?_⟩⟩
  · have : (q : ℝ) ≤ n := by nlinarith only [hqu, hδ', hn₀]
    exact_mod_cast this
  · have := hy.2 i k hik
    change 10 * ((q : ℝ) + q) < dist (y i) (y k)
    linarith only [this, hqu, hn]
  · refine moved_subset ?_
    have hcl := Nat.le_ceil ((ρ + 1) * n)
    have hyi := hy.1 i
    rw [extent, Nat.add_sub_cancel]
    push_cast
    nlinarith only [hcl, hyi, hqu, hδ', hn₀]

/-- The pairing of a word is bounded uniformly in the sites. -/
theorem letters_first (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : IsConformalScalingLimit ν S z μ F W K Δ) (ht : BoundedTwist)
    (hp : BoundedPrediction) (m : ℕ) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ r : ℕ in atTop, ∀ (l : Fin m → Base) (y : Fin m → Site),
      Spread ρ δ r y → DependsOn (letters z r l y) (box (extent ρ r) : Set Site) ∧
        prediction (letters z r l y) (extent ρ r) ≤ B := by
  obtain ⟨D, hD, c, _, hb⟩ := letter_bounds hν hS hl ht hp
  obtain ⟨P, hP, hcost⟩ := WallGate.heatedPinning ht
  refine ⟨P ^ m * (D * (80 / δ) ^ 2) ^ m, by positivity, ?_⟩
  filter_upwards [hb, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (1280 / δ)]
    with n hn hnl l y hy
  have hn₁ : 1280 ≤ δ * n := by
    have := (div_le_iff₀ hδ).mp hnl
    linarith only [this]
  obtain ⟨q, hq, hqn, hql, hqy⟩ := small_cube (m := m) (ρ := ρ) hδ hδ'
    (by linarith only [hn₁] : 80 ≤ δ * n)
  obtain ⟨hap, hin⟩ := hqy y hy
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast hq
  have h16 : 16 ≤ q := by
    have : (16 : ℝ) ≤ q := by linarith only [hql, hn₁]
    exact_mod_cast this
  have hs (i : Fin m) : DependsOn (slot z n (l i)) (box q : Set Site) :=
    (slot_support z n (l i)).mono (Finset.coe_subset.mpr (Cut.box_subset (by omega)))
  constructor
  · intro σ τ he
    change (∏ i, slot z n (l i) fun u => σ (y i + u)) = ∏ i, slot z n (l i) fun u => τ (y i + u)
    refine Finset.prod_congr rfl fun i _ => hs i fun u hu => he (y i + u) ?_
    refine Cut.box_subset (Nat.sub_le _ _) (hin i ((StatisticalMechanics.mem_move (y i) _).mpr ?_))
    exact Cut.box_subset (by omega) hu
  · refine (Gap.Infinity.product_price hap (fun _ => hq) (Nat.succ_pos _) hin hP
      (fun _ => (hcost betaChi Threshold.betaChi_pos.le le_rfl q hq).1)
      (fun i => slot_bounded z n (l i)) hs).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine (Finset.prod_le_prod₀ (g := fun _ => D * (80 / δ) ^ 2)
      (fun i _ => prediction_nonneg _ _) fun i _ => ?_).trans_eq
        (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
    refine ((hn (l i)).1 q h16 hqn).trans (mul_le_mul_of_nonneg_left ?_ hD.le)
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    rw [div_le_div_iff₀ hq₀ hδ]
    linarith only [hql]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector
end
