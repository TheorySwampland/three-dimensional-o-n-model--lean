module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Moment.Sign.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Signed

/-!
# Centered words of even degree fade with a power above one

The product of finitely many normalized spins at separated sites is
bounded in the first absolute moment at the scale of its extent. A word
of even degree is even in both colors or odd in both colors, so its
centered reading fades with one common power, uniformly in the sites.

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
open Mesh.Grid (centered)
open Stress.Fixed.Construction.Response (mesh)
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction QFTInfra.Foundation
open Lattice.Bound (Base base base_bounded)
open Displacement.Fold (count prod_colors Internal)
open Moment.Sign (Crossed)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {F : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {m : ℕ} {g C ρ δ : ℝ}

/-- Readings of even degree lose the power g, in the first absolute moment. -/
def Gains (ν : ProbabilityMeasure (SpinConfiguration 2)) (g C : ℝ) : Prop :=
  ∀ᶠ r : ℕ in atTop, ∀ X : Observable, IsBoundedObservable X →
    DependsOn X (box r : Set Site) → (Internal X ∨ Crossed X) → ∀ s : ℕ, r ≤ s →
      prediction (centered ν X) s ≤ C * ((r : ℝ) / s) ^ g * prediction X r

/-- Normalized spins with labels l at the sites y. -/
def spins (z : Spacing → Spacing) (r : ℕ) (l : Fin m → Fin 2) (y : Fin m → Site) : Observable :=
  boxWord y fun i => base z (mesh r) (.inl (l i))

theorem spins_apply (z : Spacing → Spacing) (r : ℕ) (l : Fin m → Fin 2) (y : Fin m → Site)
    (σ : SpinConfiguration 2) :
    spins z r l y σ = ∏ i, (z (mesh r)).val * (σ (y i)).val (l i) := by
  change (∏ i, (z (mesh r)).val * (σ (y i + 0)).val (l i)) = _
  simp only [add_zero]

theorem spins_bounded (z : Spacing → Spacing) (r : ℕ) (l : Fin m → Fin 2) (y : Fin m → Site) :
    IsBoundedObservable (spins z r l y) :=
  Transfer.group_bounded (fun i => base_bounded z (mesh r) (.inl (l i))) y Finset.univ

theorem spins_local (z : Spacing → Spacing) (r : ℕ) (l : Fin m → Fin 2) {y : Fin m → Site}
    {n : ℕ} (hy : ∀ i, y i ∈ box n) : DependsOn (spins z r l y) (box n : Set Site) := by
  intro σ τ he
  simp only [spins_apply, he _ (hy _)]

theorem count_total (l : Fin m → Fin 2) : count l 0 + count l 1 = m := by
  have h (k : Fin m) : (¬ l k = 0) ↔ l k = 1 := by omega
  have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
    (fun k => l k = 0)
  simp only [h, Finset.card_univ, Fintype.card_fin] at hc
  exact hc

theorem spins_even (z : Spacing → Spacing) (r : ℕ) (l : Fin m → Fin 2) (y : Fin m → Site)
    (hm : Even m) : Internal (spins z r l y) ∨ Crossed (spins z r l y) := by
  let s (e : Fin 2 → Bool) (i : Fin 2) : ℝ := if e i then -1 else 1
  have hs (e : Fin 2 → Bool) (σ τ : SpinConfiguration 2)
      (h : ∀ (x : Site) (i : Fin 2), (τ x).val i = if e i then -(σ x).val i else (σ x).val i) :
      spins z r l y τ = (s e 0 ^ count l 0 * s e 1 ^ count l 1) * spins z r l y σ := by
    rw [← prod_colors l (s e), spins_apply, spins_apply, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [h]
    unfold s
    split <;> ring
  have ht := count_total l
  rcases Nat.even_or_odd (count l 0) with h₀ | h₀
  · have h₁ : Even (count l 1) := (Nat.even_add.mp (by rwa [ht])).mp h₀
    refine .inl fun e σ τ h => ?_
    rw [hs e σ τ h]
    unfold s
    split <;> split <;> simp [h₀.neg_one_pow, h₁.neg_one_pow]
  · have h₁ : Odd (count l 1) := by
      rw [← Nat.not_even_iff_odd, ← Nat.even_add.mp (by rwa [ht]), Nat.not_even_iff_odd]
      exact h₀
    refine .inr fun e σ τ h => ?_
    rw [hs e σ τ h]
    unfold s
    split <;> split <;> simp [h₀.neg_one_pow, h₁.neg_one_pow]

/-- The separation and the extent of the sites, in units of the resolution. -/
def Spread (ρ δ : ℝ) (r : ℕ) (y : Fin m → Site) : Prop :=
  (∀ i, ‖y i‖ ≤ ρ * r) ∧ ∀ i k, i ≠ k → δ * r ≤ dist (y i) (y k)

/-- The radius of the first cube around the word. -/
def extent (ρ : ℝ) (r : ℕ) : ℕ := ⌈(ρ + 1) * r⌉₊ + 1

theorem extent_le (hρ : 0 ≤ ρ) {r : ℕ} (hr : 1 ≤ r) : (extent ρ r : ℝ) ≤ (ρ + 3) * r := by
  have h := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (ρ + 1) * r)).le
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  rw [extent]
  push_cast
  linarith only [h, hr']

theorem spread_local {r : ℕ} {y : Fin m → Site} (h : Spread ρ δ r y) (i : Fin m) :
    y i ∈ box (extent ρ r) := by
  refine box_real.mpr ((h.1 i).trans ?_)
  have hc := Nat.le_ceil ((ρ + 1) * r)
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  rw [extent]
  push_cast
  linarith only [hc, hr]

/-- The first moment on the first cube is bounded uniformly in the sites. -/
theorem spins_first (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ F W K Δ) (ht : BoundedTwist) (m : ℕ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ r : ℕ in atTop, ∀ (l : Fin m → Fin 2) (y : Fin m → Site),
      Spread ρ δ r y → prediction (spins z r l y) (extent ρ r) ≤ B := by
  obtain ⟨A, hA, ha⟩ := spin_below hν hS h ht
  obtain ⟨C, hC, hc⟩ := WallGate.heatedPinning ht
  refine ⟨C ^ m * (A * (80 / δ) ^ (7 / 8 : ℝ)) ^ m, by positivity, ?_⟩
  filter_upwards [ha, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (80 / δ)]
    with r hr hrl l y hy
  have hp : 80 ≤ δ * r := by rwa [div_le_iff₀ hδ, mul_comm] at hrl
  have hr₀ : (0 : ℝ) < r := by
    by_contra hn
    nlinarith only [hn, hp, hδ]
  let q := ⌊δ * r / 40⌋₊
  have hqu : (q : ℝ) ≤ δ * r / 40 := Nat.floor_le (by positivity)
  have hql : δ * r / 80 ≤ q := by
    have := Nat.lt_floor_add_one (δ * r / 40)
    change δ * r / 40 < (q : ℝ) + 1 at this
    linarith only [this, hp]
  have hq₀ : (0 : ℝ) < q := by linarith only [hql, hp]
  have hq : 0 < q := by exact_mod_cast hq₀
  have hqr : q ≤ r := by
    have : (q : ℝ) ≤ r := by nlinarith only [hqu, hδ', hr₀]
    exact_mod_cast this
  have hap : ApartAt y fun _ => q := by
    intro i k hik
    have := hy.2 i k hik
    change 10 * ((q : ℝ) + q) < dist (y i) (y k)
    linarith only [this, hqu, hp]
  have hin (i : Fin m) : StatisticalMechanics.move (y i) (box (4 * q)) ⊆ box (extent ρ r - 1) := by
    refine moved_subset ?_
    have hcl := Nat.le_ceil ((ρ + 1) * r)
    have hyi := hy.1 i
    rw [extent, Nat.add_sub_cancel]
    push_cast
    nlinarith only [hcl, hyi, hqu, hδ', hr₀]
  have hpr := Gap.Infinity.product_price (X := fun i => base z (mesh r) (.inl (l i))) hap
    (fun _ => hq) (Nat.succ_pos _) hin hC
    (fun _ => (hc betaChi Threshold.betaChi_pos.le le_rfl q hq).1)
    (fun i => base_bounded z (mesh r) (.inl (l i)))
    (fun i => (Lattice.Bound.base_support z (mesh r) (.inl (l i))).mono
      (Finset.coe_subset.mpr (Cut.box_subset hq)))
  refine hpr.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (Finset.prod_le_prod₀ (fun i _ => prediction_nonneg _ _)
    (g := fun _ => A * (80 / δ) ^ (7 / 8 : ℝ)) fun i _ => ?_).trans_eq
      (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
  refine (hr (l i) q hq hqr).trans (mul_le_mul_of_nonneg_left ?_ hA.le)
  refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
  rw [div_le_div_iff₀ hq₀ hδ]
  linarith only [hql]

/-- The common power for all centered words of even degree. -/
theorem word_fades (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ F W K Δ) (ht : BoundedTwist) (hG : Gains ν g C)
    (hg : 0 ≤ g) (hC : 0 < C) (hm : Even m) (hρ : 0 ≤ ρ) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ r : ℕ in atTop, ∀ (l : Fin m → Fin 2) (y : Fin m → Site),
      Spread ρ δ r y → ∀ n : ℕ, (ρ + 3) * r ≤ n →
        DependsOn (centered ν (spins z r l y)) (box n : Set Site) ∧
          prediction (centered ν (spins z r l y)) n ≤ D * ((r : ℝ) / n) ^ g := by
  obtain ⟨B, hB, hb⟩ := spins_first (ρ := ρ) hν hS h ht m hδ hδ'
  have he : Tendsto (extent ρ) atTop atTop := by
    refine tendsto_atTop_mono (fun r => ?_) tendsto_id
    have h₁ := Nat.le_ceil ((ρ + 1) * r)
    have h₂ : (r : ℝ) ≤ (ρ + 1) * r := le_mul_of_one_le_left (Nat.cast_nonneg r) (by linarith)
    have h₃ : r ≤ ⌈(ρ + 1) * r⌉₊ := by exact_mod_cast h₂.trans h₁
    exact h₃.trans (Nat.le_succ _)
  refine ⟨C * (ρ + 3) ^ g * B, by positivity, ?_⟩
  filter_upwards [hb, he.eventually hG, eventually_ge_atTop 1] with r hr hgr hr₁ l y hy n hn
  have hl := extent_le hρ hr₁
  have hen : extent ρ r ≤ n := by exact_mod_cast hl.trans hn
  have hd := spins_local z r l fun i => spread_local hy i
  have hr₀ : (0 : ℝ) < r := by exact_mod_cast hr₁
  have hn₀ : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn
  refine ⟨fun σ τ hs => congrArg (· - _) (dependsOn_box_mono hen hd hs), ?_⟩
  refine (hgr _ (spins_bounded z r l y) hd (spins_even z r l y hm) n hen).trans ?_
  have hpow : ((extent ρ r : ℝ) / n) ^ g ≤ (ρ + 3) ^ g * ((r : ℝ) / n) ^ g := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ hg
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hl hn₀.le
  calc
    _ ≤ C * ((ρ + 3) ^ g * ((r : ℝ) / n) ^ g) * B :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpow hC.le) (hr l y hy) (prediction_nonneg _ _)
        (by positivity)
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector
end
