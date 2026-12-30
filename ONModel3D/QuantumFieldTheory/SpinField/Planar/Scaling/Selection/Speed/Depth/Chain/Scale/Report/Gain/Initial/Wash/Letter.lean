module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Wash.Separate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Wash.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Likelihood
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Block.Scale
import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Buffered
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Private letters of the spins inherit the correlation bound of the
spins. The inner event is invariant under the common flip of all its
letters and the outer event is arbitrary. The bound does not depend on
the lattice width of a letter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain

open Critical MeasureTheory NonGaussian StatisticalMechanics
open Equator.Window.Ramp.Budget.Trial.Relay (turn)
open Recovery.Letter (Sensor Word)
open Stress.Fixed.Construction.Mesh.Root.Block (region tile width)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] {c : Site} {L N : ℕ} {S : Finset Site}
    {F H : Word A N → ℝ}

/-- The common half turn of the spins acts on every letter by e. -/
def Flips (P : Sensor A c L) (e : A ≃ A) : Prop :=
  ∀ σ i a, (P.read (turn (-1) σ) i).mass (e a) = (P.read σ i).mass a

def letterMean (P : Sensor A c L) (F : Word A N → ℝ) (σ : Ω) : ℝ := ∑ y, P.weight y σ * F y

variable (P : Sensor A c L)

theorem letterMean_eq (F : Word A N → ℝ) (σ : Ω) : letterMean P F σ =
    ∑ y : ↥(box N) → A, (∏ i, (P.read σ i.val).mass (y i)) * F y := rfl

theorem weight_total (N : ℕ) (σ : Ω) : ∑ y : Word A N, P.weight y σ = 1 := (P.array N σ).total

theorem letterMean_measurable (F : Word A N → ℝ) : Measurable (letterMean P F) :=
  Finset.measurable_sum _ fun y _ => (P.weight_test y).1.mul_const _

theorem letterMean_nonneg (hF : ∀ y, 0 ≤ F y) (σ : Ω) : 0 ≤ letterMean P F σ :=
  Finset.sum_nonneg fun y _ => mul_nonneg (P.weight_pos y σ).le (hF y)

theorem letterMean_le_one (hF : ∀ y, F y ≤ 1) (σ : Ω) : letterMean P F σ ≤ 1 :=
  (Finset.sum_le_sum fun y _ => mul_le_of_le_one_right (P.weight_pos y σ).le (hF y)).trans_eq
    (weight_total P N σ)

theorem letterMean_depends (hF : ReadsOn (fun i : ↥(box N) => i.val ∈ S) F) :
    DependsOn (letterMean P F) (region c L S : Set Site) := by
  intro σ τ h
  rw [letterMean_eq,letterMean_eq]
  refine mean_congr (S := fun i : ↥(box N) => i.val ∈ S) (m := fun i : ↥(box N) => (P.read σ i.val).mass)
    (m' := fun i : ↥(box N) => (P.read τ i.val).mass) (fun i => (P.read σ i.val).total)
    (fun i => (P.read τ i.val).total) hF fun i hi => funext fun a => ?_
  exact P.support i.val a fun x hx => h x
    (Stress.Fixed.Construction.Mesh.Root.Block.tile_subset hi hx)

theorem letterMean_mul (hF : ReadsOn (fun i : ↥(box N) => i.val ∈ S) F)
    (hH : ReadsOn (fun i : ↥(box N) => ¬ i.val ∈ S) H) (σ : Ω) :
    letterMean P (fun y => F y * H y) σ = letterMean P F σ * letterMean P H σ := by
  rw [letterMean_eq,letterMean_eq,letterMean_eq]
  exact mean_mul (S := fun i : ↥(box N) => i.val ∈ S) (m := fun i : ↥(box N) =>
    (P.read σ i.val).mass) (fun i => (P.read σ i.val).total) hF hH

theorem letterMean_flip {e : A ≃ A} (he : Flips P e) (hF : ∀ y, F (fun i => e (y i)) = F y)
    (σ : Ω) : letterMean P F (turn (-1) σ) = letterMean P F σ := by
  unfold letterMean
  rw [← (Equiv.piCongrRight fun _ : ↥(box N) => e).sum_comp]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h : P.weight (Equiv.piCongrRight (fun _ : ↥(box N) => e) y) (turn (-1) σ) = P.weight y σ :=
    Finset.prod_congr rfl fun i _ => he σ i.val (y i)
  rw [h]
  exact congrArg (P.weight y σ * ·) (hF y)

variable [MeasurableSpace A] [MeasurableSingletonClass A]

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem letterMean_integral (ν : ProbabilityMeasure Ω) (F : Word A N → ℝ) :
    (∫ σ, letterMean P F σ ∂ν.toMeasure) = ∑ y, P.mass ν y * F y := by
  unfold letterMean
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun y _ => integral_mul_const _ _
  · exact fun y _ => (Integrable.of_bound (P.weight_test y).1.aestronglyMeasurable 1
      (ae_of_all _ (P.weight_test y).2)).mul_const _

private theorem ratio_le {n m : ℕ} (hn : 1 ≤ n) (h : n ≤ m) (L : ℕ) :
    ((n*width L+L : ℕ):ℝ)/((m*width L+L : ℕ):ℝ) ≤ (2*(n:ℝ)+1)/(2*(m:ℝ)+1) := by
  have hm : 0 < m*width L+L := Nat.add_pos_left (Nat.mul_pos (hn.trans h)
    (Stress.Fixed.Construction.Mesh.Root.Block.width_pos L)) L
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr hm) (by positivity)]
  have h' : (n:ℝ) ≤ m := Nat.cast_le.mpr h
  unfold width
  push_cast
  linarith only [h']

theorem letter_correlation : ∃ γ : ℝ, 2 < γ ∧ γ < 3 ∧ ∀ p : ℕ, 2 ≤ p → ∃ C : ℝ, 1 ≤ C ∧
    ∀ (ν : ProbabilityMeasure Ω), IsFreeBoundaryState betaChi ν →
      ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
        {c : Site} {L N : ℕ} (P : Sensor A c L) (e : A ≃ A), Flips P e →
        ∀ n m : ℕ, 1 ≤ n → n ≤ m → ∀ F H : Word A N → ℝ,
          (∀ y, 0 ≤ F y) → (∀ y, F y ≤ 1) → ReadsOn (fun i => i.val ∈ box n) F →
          (∀ y, F (fun i => e (y i)) = F y) →
          (∀ y, 0 ≤ H y) → (∀ y, H y ≤ 1) → ReadsOn (fun i => ¬ i.val ∈ box m) H →
          (∑ y, P.mass ν y * (F y * H y)) ≤
            2 * (∑ y, P.mass ν y * F y) * (∑ y, P.mass ν y * H y) +
              C * ((2*(n:ℝ)+1)/(2*(m:ℝ)+1))^γ * (∑ y, P.mass ν y * H y)^(1-1/(p:ℝ)) := by
  obtain ⟨γ,hγ,hγ',h⟩ := even_correlation
  refine ⟨γ,hγ,hγ',fun p hp => ?_⟩
  obtain ⟨C,hC,hc⟩ := h p hp
  refine ⟨C,hC,?_⟩
  intro ν hν A _ _ _ c L N P e he n m hn hnm F H h₀ h₁ hF hE hh₀ hh₁ hH
  have hb := LayerBridge.Surface.box_mono hnm
  have hH' : ReadsOn (fun i : ↥(box N) => ¬ i.val ∈ box n) H := fun y z h =>
    hH y z fun i hi => h i fun hi' => hi (hb hi')
  have hd := letterMean_depends P (S := box n) hF
  rw [Stress.Fixed.Construction.Mesh.Root.Block.region_box] at hd
  have ho : DependsOn (letterMean P H) (move c (box (m*width L+L)) : Set Site)ᶜ := by
    have ht := letterMean_depends P (S := box N \ box m) (F := H) fun y z h => hH y z fun i hi =>
      h i (Finset.mem_sdiff.mpr ⟨i.property,hi⟩)
    refine ht.mono fun x hx hx' => ?_
    rw [← Stress.Fixed.Construction.Mesh.Root.Block.region_box] at hx'
    exact (Finset.mem_sdiff.mp (Stress.Fixed.Construction.Mesh.Root.Block.mem_region.mp hx)).2
      (Stress.Fixed.Construction.Mesh.Root.Block.mem_region.mp hx')
  have hl : 1 ≤ n*width L+L := Nat.le_add_right_of_le (Nat.mul_pos hn
    (Stress.Fixed.Construction.Mesh.Root.Block.width_pos L))
  have ht := hc ν hν c (n*width L+L) (m*width L+L) hl
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hnm) L) (letterMean P F) (letterMean P H)
    (letterMean_measurable P F) (letterMean_nonneg P h₀) (letterMean_le_one P h₁) hd
    (letterMean_flip P he hE) (letterMean_measurable P H) (letterMean_nonneg P hh₀)
    (letterMean_le_one P hh₁) ho
  rw [← integral_congr_ae (ae_of_all _ (letterMean_mul P hF hH')),letterMean_integral,
    letterMean_integral,letterMean_integral] at ht
  refine ht.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg
    (Finset.sum_nonneg fun y _ => mul_nonneg (P.mass_pos ν y).le (hh₀ y)) _)))
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (ratio_le hn hnm L)
    (by linarith only [hγ])) (zero_le_one.trans hC)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain
end
