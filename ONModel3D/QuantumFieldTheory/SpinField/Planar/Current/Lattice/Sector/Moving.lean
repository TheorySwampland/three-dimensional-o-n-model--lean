module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Change

/-!
# Moving the letters of a word

The normalized pairing at one index is Lipschitz in the sites, in units
of the resolution, with one constant for all separated positions. Hence
its limit does not see bounded displacements, and the cells of a point
can be replaced by any sites converging to it.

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

open Gap.Compact (ApartAt)
open Critical.Interaction hiding radius
open Scaling
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction QFTInfra.Foundation
open Stress.Fixed.Gap.Screen.Flow (BoundedPrediction)
open Lattice.Bound (Base)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {F : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {m a b : ℕ}
  {η ρ δ : ℝ} {r h : ℕ → ℕ} {A : ℕ → ℝ}

/-- The change of the prediction on the first cube around the word. -/
theorem letters_change (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : IsConformalScalingLimit ν S z μ F W K Δ) (ht : BoundedTwist)
    (hp : BoundedPrediction) (m : ℕ) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ C ω : ℝ, 0 < C ∧ 0 < ω ∧ ∀ᶠ r : ℕ in atTop, ∀ (l : Fin m → Base) (y y' : Fin m → Site),
      Spread ρ δ r y → ∀ L : ℕ, 1 ≤ L → (L : ℝ) ≤ ω * r → (∀ i, y' i - y i ∈ box L) →
        DependsOn (letters z r l y' - letters z r l y) (box (extent ρ r) : Set Site) ∧
        prediction (letters z r l y' - letters z r l y) (extent ρ r) ≤ C * (L / r) := by
  obtain ⟨D, hD, c, hc₂, hb⟩ := letter_bounds hν hS hl ht hp
  obtain ⟨P, hP, hcost⟩ := WallGate.heatedPinning ht
  let U := D * (80 / δ) ^ 2
  let M := max 1 (2 * U)
  have hU : 0 < U := by positivity
  have hM : 1 ≤ M := le_max_left _ _
  have hM₀ : 0 < M := zero_lt_one.trans_le hM
  have hc₀ : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
  refine ⟨(m + 1) * (P ^ m * (M ^ m * (16 * (80 / δ) * U))), δ / (80 * c), by positivity,
    by positivity, ?_⟩
  filter_upwards [hb, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
    (80 * (c * 16) / δ)] with r hr hrl l y y' hy L hL hLω hyy
  have hp₁ : 80 * (c * 16) ≤ δ * r := by
    have := (div_le_iff₀ hδ).mp hrl
    linarith only [this]
  have hc₁ : (2 : ℝ) ≤ c := by exact_mod_cast hc₂
  have hp₀ : 80 ≤ δ * r := by nlinarith only [hp₁, hc₁]
  have hr₀ : (0 : ℝ) < r := by
    by_contra hn
    nlinarith only [hn, hp₀, hδ]
  let q := ⌊δ * r / 40⌋₊
  have hqu : (q : ℝ) ≤ δ * r / 40 := Nat.floor_le (by positivity)
  have hql : δ * r / 80 ≤ q := by
    have := Nat.lt_floor_add_one (δ * r / 40)
    change δ * r / 40 < (q : ℝ) + 1 at this
    linarith only [this, hp₀]
  have hq₀ : (0 : ℝ) < q := by linarith only [hql, hp₀]
  have hq : 0 < q := by exact_mod_cast hq₀
  have hqr : q ≤ r := by
    have : (q : ℝ) ≤ r := by nlinarith only [hqu, hδ', hr₀]
    exact_mod_cast this
  have hcL : c * L ≤ q := by
    have : (c : ℝ) * L ≤ δ * r / 80 := by
      refine (mul_le_mul_of_nonneg_left hLω hc₀.le).trans_eq ?_
      field_simp
    exact_mod_cast this.trans hql
  have hc16 : c * 16 ≤ q := by
    have : (c : ℝ) * 16 ≤ δ * r / 80 := by linarith only [hp₁]
    exact_mod_cast this.trans hql
  have hcm : c * max 16 L ≤ q := by
    rcases le_total 16 L with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  have h2q : 2 * max 16 L ≤ q := (Nat.mul_le_mul_right _ hc₂).trans hcm
  have h16 : 16 ≤ q := by omega
  have hrq : (r : ℝ) / q ≤ 80 / δ := by
    rw [div_le_div_iff₀ hq₀ hδ]
    linarith only [hql]
  have hrq₂ : D * ((r : ℝ) / q) ^ 2 ≤ U :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrq 2) hD.le
  let B (i : Fin m) := slot z r (l i)
  let G (i : Fin m) := shift (y' i - y i) (B i)
  have hB (i) : IsBoundedObservable (B i) := slot_bounded z r (l i)
  have hG (i) : IsBoundedObservable (G i) := (hB i).translate _
  have hBs (i) : DependsOn (B i) (box q : Set Site) := (slot_support z r (l i)).mono
    (Finset.coe_subset.mpr (Cut.box_subset (by omega)))
  have hGs (i) : DependsOn (G i) (box q : Set Site) :=
    ((⟨hB i, slot_support z r (l i)⟩ : Local 2 (B i)).translate (hyy i)).depends.mono
      (Finset.coe_subset.mpr (Cut.box_subset (by omega)))
  have hBp (i) : prediction (B i) q ≤ U := ((hr (l i)).1 q h16 hqr).trans hrq₂
  have hratio : (((max 16 L : ℕ) : ℝ)) / q ≤ 1 :=
    (div_le_one hq₀).mpr (by exact_mod_cast (by omega : max 16 L ≤ q))
  have hd (i) : prediction (G i - B i) q ≤ (((max 16 L : ℕ) : ℝ)) / q * U := by
    refine ((hr (l i)).2 L (y' i - y i) (hyy i) q hcm hqr).trans ?_
    calc
      _ = (((max 16 L : ℕ) : ℝ)) / q * (D * ((r : ℝ) / q) ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hrq₂ (by positivity)
  have hGp (i) : prediction (G i) q ≤ 2 * U := by
    have h := prediction_add_le ((hG i).sub (hB i)) (hB i) q
    rw [sub_add_cancel] at h
    have h₁ := (hd i).trans (mul_le_of_le_one_left hU.le hratio)
    linarith only [h, h₁, hBp i]
  have hap : ApartAt y fun _ => q := by
    intro i k hik
    have := hy.2 i k hik
    change 10 * ((q : ℝ) + q) < dist (y i) (y k)
    linarith only [this, hqu, hp₀]
  have hin (i : Fin m) : StatisticalMechanics.move (y i) (box (4 * q)) ⊆ box (extent ρ r - 1) := by
    refine moved_subset ?_
    have hcl := Nat.le_ceil ((ρ + 1) * r)
    have hyi := hy.1 i
    rw [extent, Nat.add_sub_cancel]
    push_cast
    nlinarith only [hcl, hyi, hqu, hδ', hr₀]
  have hword : letters z r l y' = boxWord y G := by
    funext σ
    change (∏ i, slot z r (l i) fun u => σ (y' i + u)) =
      ∏ i, slot z r (l i) fun u => σ (y i + (y' i - y i + u))
    refine Finset.prod_congr rfl fun i _ => congrArg (slot z r (l i)) (funext fun u => ?_)
    congr 1
    abel
  have ht := telescope hP (fun n hn => (hcost betaChi Threshold.betaChi_pos.le le_rfl n hn).1)
    hap hq (Nat.succ_pos ⌈(ρ + 1) * r⌉₊) hin hG hB hGs hBs hM
    (fun i => (hGp i).trans (le_max_right _ _))
    (fun i => ((hBp i).trans (by linarith only [hU])).trans (le_max_right _ _)) hd
  have hdep (X : Fin m → Observable) (hX : ∀ i, DependsOn (X i) (box q : Set Site)) :
      DependsOn (boxWord y X) (box (extent ρ r) : Set Site) := by
    intro σ τ he
    change (∏ i, X i fun u => σ (y i + u)) = ∏ i, X i fun u => τ (y i + u)
    refine Finset.prod_congr rfl fun i _ => hX i fun u hu => he (y i + u) ?_
    refine Cut.box_subset (Nat.sub_le _ _) (hin i ((StatisticalMechanics.mem_move (y i) _).mpr ?_))
    exact Cut.box_subset (by omega) hu
  rw [hword]
  refine ⟨fun σ τ he => congrArg₂ (· - ·) (hdep G hGs he) (hdep B hBs he), ht.trans ?_⟩
  have hL₀ : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hmax : (((max 16 L : ℕ) : ℝ)) / q ≤ 16 * (80 / δ) * (L / r) := by
    have h₁ : (((max 16 L : ℕ) : ℝ)) ≤ 16 * L := by
      exact_mod_cast (by omega : max 16 L ≤ 16 * L)
    rw [div_le_iff₀ hq₀]
    have h₂ : (r : ℝ) ≤ 80 / δ * q := (div_le_iff₀ hq₀).mp hrq
    calc
      _ ≤ 16 * (L : ℝ) := h₁
      _ = 16 * (L / r) * r := by field_simp
      _ ≤ 16 * (L / r) * (80 / δ * q) := mul_le_mul_of_nonneg_left h₂ (by positivity)
      _ = _ := by ring
  calc
    _ ≤ (m + 1 : ℝ) * (P ^ m * (M ^ m * (16 * (80 / δ) * (L / r) * U))) := by
      gcongr
      linarith
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector
end
