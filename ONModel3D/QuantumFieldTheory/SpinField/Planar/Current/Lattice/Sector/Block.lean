module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Tame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity.Update

/-!
# Separated blocks under the functional

Each block carries its own power of the radius. A product of separated
blocks is bounded by the product of their predictions on small cubes, so
the functional is bounded by the corresponding powers of the separation.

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

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {a b m : ℕ}
  {η : ℝ} {r h : ℕ → ℕ} {A : ℕ → ℝ} {g C d δ R : ℝ}

/-- A family whose predictions decay with the power g beyond d times the
sequence of radii, where it is also supported. -/
def Fades (r : ℕ → ℕ) (g C d : ℝ) (X : ℕ → Observable) : Prop :=
  ∀ᶠ j in atTop, IsBoundedObservable (X j) ∧ ∀ n : ℕ, d * r j ≤ n →
    DependsOn (X j) (box n : Set Site) ∧ prediction (X j) n ≤ C * ((r j : ℝ) / n) ^ g

/-- The product of translated blocks. -/
def blocks (X : Fin m → ℕ → Observable) (x : Fin m → ℕ → Site) (j : ℕ) : Observable :=
  boxWord (fun i => x i j) fun i => X i j

theorem blocks_apply (X : Fin m → ℕ → Observable) (x : Fin m → ℕ → Site) (j : ℕ) :
    blocks X x j = ∏ i, shift (x i j) (X i j) := by
  funext σ
  rw [Finset.prod_apply]
  rfl

theorem blocks_bounded {X : Fin m → ℕ → Observable} {x : Fin m → ℕ → Site} {j : ℕ}
    (hX : ∀ i, IsBoundedObservable (X i j)) : IsBoundedObservable (blocks X x j) := by
  have h := Transfer.group_bounded hX (fun i => x i j) Finset.univ
  exact h

theorem box_real {x : Site} {n : ℕ} : x ∈ box n ↔ ‖x‖ ≤ (n : ℝ) := mem_box_norm

theorem moved_subset {x : Site} {q n : ℕ} (h : ‖x‖ + q ≤ (n : ℝ)) :
    StatisticalMechanics.move x (box q) ⊆ box n := by
  intro y hy
  have hq : y - x ∈ box q := (StatisticalMechanics.mem_move x _).mp (by simpa using hy)
  have ht := norm_add_le (y - x) x
  rw [sub_add_cancel] at ht
  exact box_real.mpr (by linarith only [ht, h, box_real.mp hq])

/-- The blocks form one tame family with an explicit bound. -/
theorem blocks_within (hC₀ : 0 < C) (hc : ∀ n : ℕ, 0 < n →
      WallGate.Cost betaChi (box (4 * n)) (box n) (cubeWall (4 * n)) C)
    (hr : Tendsto r atTop atTop) {X : Fin m → ℕ → Observable} {x : Fin m → ℕ → Site}
    {g D d : Fin m → ℝ} (hX : ∀ i, Fades r (g i) (D i) (d i) (X i)) (hg : ∀ i, 0 ≤ g i)
    (hD : ∀ i, 0 ≤ D i) (hδ : 1 ≤ δ) (hd : ∀ i, 80 * d i ≤ δ) (hR : 1 ≤ R)
    (hx : ∀ i, ∀ᶠ j in atTop, ‖x i j‖ ≤ R * r j)
    (hs : ∀ i k, i ≠ k → ∀ᶠ j in atTop, δ * r j ≤ dist (x i j) (x k j)) :
    Within r (fun j => ⌈(R + δ) * r j⌉₊ + 1) (4 * (R + δ))
      (C ^ m * ∏ i, D i * (80 / δ) ^ g i) (blocks X x) := by
  have hall : ∀ᶠ j in atTop, (∀ i, IsBoundedObservable (X i j) ∧ ∀ n : ℕ, d i * r j ≤ n →
      DependsOn (X i j) (box n : Set Site) ∧
        prediction (X i j) n ≤ D i * ((r j : ℝ) / n) ^ g i) ∧
      (∀ i, ‖x i j‖ ≤ R * r j) ∧ (∀ i k, i ≠ k → δ * r j ≤ dist (x i j) (x k j)) ∧
      (80 : ℝ) ≤ r j := by
    refine (eventually_all.mpr hX).and ((eventually_all.mpr hx).and
      ((eventually_all.mpr fun i => eventually_all.mpr fun k => ?_).and
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hr |>.eventually_ge_atTop 80)))
    by_cases hik : i = k
    · exact .of_forall fun _ hne => (hne hik).elim
    · exact (hs i k hik).mono fun _ h _ => h
  let q (j : ℕ) : ℕ := ⌊δ * r j / 40⌋₊
  have hq {j : ℕ} (hj : (80 : ℝ) ≤ r j) : δ * r j / 80 ≤ q j ∧ (q j : ℝ) ≤ δ * r j / 40 ∧
      0 < q j := by
    have hp : 80 ≤ δ * r j := by nlinarith only [hj, hδ]
    have h₁ := Nat.floor_le (by positivity : 0 ≤ δ * r j / 40)
    have h₂ := Nat.lt_floor_add_one (δ * r j / 40)
    have h₃ : δ * r j / 80 ≤ q j := by
      change δ * r j / 80 ≤ (⌊δ * r j / 40⌋₊ : ℝ)
      linarith only [h₂, hp]
    refine ⟨h₃, h₁, ?_⟩
    have : (0 : ℝ) < q j := by linarith only [h₃, hp]
    exact_mod_cast this
  have hdep {j : ℕ} (hj : (80 : ℝ) ≤ r j) (i : Fin m) : d i * r j ≤ q j := by
    refine le_trans ?_ (hq hj).1
    have := mul_le_mul_of_nonneg_right (hd i) (Nat.cast_nonneg (α := ℝ) (r j))
    linarith only [this]
  have hin {j : ℕ} (hj : (80 : ℝ) ≤ r j) (i : Fin m) (hi : ‖x i j‖ ≤ R * r j) :
      ‖x i j‖ + ((4 * q j : ℕ) : ℝ) ≤ ((⌈(R + δ) * r j⌉₊ : ℕ) : ℝ) := by
    have h₁ := Nat.le_ceil ((R + δ) * r j)
    have h₂ := (hq hj).2.1
    have h₃ : 0 ≤ δ * r j := by positivity
    push_cast
    linarith only [h₁, h₂, h₃, hi]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hall] with j hj
    exact blocks_bounded fun i => (hj.1 i).1
  · filter_upwards [hall] with j ⟨h₁, h₂, _, h₄⟩
    intro σ τ he
    change (∏ i, X i j fun u => σ (x i j + u)) = ∏ i, X i j fun u => τ (x i j + u)
    refine Finset.prod_congr rfl fun i _ => ((h₁ i).2 (q j) (hdep h₄ i)).1 fun u hu => ?_
    refine he (x i j + u) (box_real.mpr ?_)
    have ht := norm_add_le (x i j) u
    have hu' := box_real.mp hu
    have hi := hin h₄ i (h₂ i)
    push_cast at hi ⊢
    linarith only [ht, hu', hi, Nat.cast_nonneg (α := ℝ) (q j)]
  · filter_upwards [hall] with j ⟨_, _, _, h₄⟩
    have h₁ := Nat.le_ceil ((R + δ) * r j)
    have h₂ : (r j : ℝ) ≤ (R + δ) * r j := le_mul_of_one_le_left (by positivity) (by linarith)
    have h₃ : (r j : ℝ) ≤ ((⌈(R + δ) * r j⌉₊ : ℕ) : ℝ) := h₂.trans h₁
    exact Nat.lt_succ_of_le (by exact_mod_cast h₃)
  · filter_upwards [hall] with j ⟨_, _, _, h₄⟩
    have h₁ := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (R + δ) * r j)).le
    have h₂ : 1 ≤ (R + δ) * r j := by nlinarith only [h₄, hR, hδ]
    push_cast
    linarith only [h₁, h₂]
  · filter_upwards [hall] with j ⟨h₁, h₂, h₃, h₄⟩
    obtain ⟨hql, hqu, hqp⟩ := hq h₄
    have hap : ApartAt (fun i => x i j) fun _ => q j := by
      intro i k hik
      have := h₃ i k hik
      have hp : 0 < δ * r j := by nlinarith only [h₄, hδ]
      change 10 * ((q j : ℝ) + q j) < dist (x i j) (x k j)
      linarith only [this, hqu, hp]
    have hp := Gap.Infinity.product_price (X := fun i => X i j) hap (fun _ => hqp)
      (Nat.succ_pos ⌈(R + δ) * r j⌉₊) (fun i => moved_subset (hin h₄ i (h₂ i))) hC₀
      (fun _ => hc (q j) hqp) (fun i => (h₁ i).1)
      (fun i => ((h₁ i).2 (q j) (hdep h₄ i)).1)
    refine hp.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine Finset.prod_le_prod₀ (fun i _ => prediction_nonneg _ _) fun i _ => ?_
    refine ((h₁ i).2 (q j) (hdep h₄ i)).2.trans (mul_le_mul_of_nonneg_left ?_ (hD i))
    refine Real.rpow_le_rpow (by positivity) ?_ (hg i)
    have hq₀ : (0 : ℝ) < q j := by exact_mod_cast hqp
    have hδ₀ : 0 < δ := by linarith only [hδ]
    rw [div_le_div_iff₀ hq₀ hδ₀]
    linarith only [hql]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector
end
