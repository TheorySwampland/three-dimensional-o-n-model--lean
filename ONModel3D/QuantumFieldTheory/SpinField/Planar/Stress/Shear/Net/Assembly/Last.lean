module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Assembly.Detector

/-! A real terminal cutoff between two dyadic scales needs just
one additional difference. Its support uses the upper radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net

open Critical NonGaussian QFTInfra.Foundation MeasureTheory Filter
open Critical.Interaction hiding radius
open scoped Topology RealInnerProductSpace

open Scaling Scaling.Collision Fixed.Construction Fixed.Construction.Mesh
open Law.Sensor (measurement increment sum_increment)
open QFTInfra.WightmanAxiom (JointDistribution)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {N : MomentFamily 2}
    {J : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ D : ℝ}
    {W : Grid.Window} {H : Grid.Marks} {k : ℕ} {hk : 1 ≤ (k:ℝ)}
    {ψ : RealTest} {hm : HasProducts μ}

namespace Schedule

variable (U : Schedule)

def EndScale (M : ℝ → ℝ) : Prop :=
  ∀ᶠ t in 𝓝[>] (0:ℝ), 2 ^ U.depth t ≤ M t ∧ M t ≤ 2 ^ (U.depth t + 1)

def principal (W : Grid.Window) (H : Grid.Marks) (k : ℕ) (hk : 1 ≤ (k:ℝ))
    (Δ : ℝ) (hm : HasProducts μ) (ψ : RealTest) (M : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in U.region, ⟪measurement W H k hk (M t) Δ (U.a t) x μ ψ 0,
    probe hm (U.f t) (U.g t) 0⟫

def term (W : Grid.Window) (H : Grid.Marks) (k : ℕ) (hk : 1 ≤ (k:ℝ))
    (Δ : ℝ) (μ : FieldLaw 2) (ψ : RealTest) (M : ℝ → ℝ)
    (t : ℝ) (n : ℕ) (j : Fin 3) (x : Point 2) : Space μ :=
  if j = 0 then
    if n = U.depth t + 1 then
      measurement W H k hk (M t) Δ (U.a t) x μ ψ 0 -
        measurement W H k hk (2 ^ U.depth t) Δ (U.a t) x μ ψ 0
    else increment W H k hk Δ (U.a t) x μ ψ n 0
  else 0

def bill (p q : ℕ → ℝ) (t : ℝ) (n : ℕ) : ℝ :=
  if n = U.depth t + 1 then q (U.depth t) else p n

theorem total_bill {p q : ℕ → ℝ} (hp : Summable p) (hp₀ : ∀ i, 0 ≤ p i)
    (hq : Summable q) (hq₀ : ∀ i, 0 ≤ q i) (t : ℝ) :
    (∑ n ∈ Finset.range (U.depth t + 2), U.bill p q t n) ≤
      (∑' n, p n) + ∑' n, q n := by
  rw [Finset.sum_range_succ, show U.bill p q t (U.depth t + 1) = q (U.depth t) by
    simp [bill]]
  refine add_le_add (le_trans ?_ (hp.sum_le_tsum (Finset.range (U.depth t + 1))
    (fun i _ => hp₀ i))) (by simpa using hq.sum_le_tsum {U.depth t} (fun i _ => hq₀ i))
  refine le_of_eq (Finset.sum_congr rfl fun n hn => ?_)
  simp [bill, (Finset.mem_range.mp hn).ne]

theorem term_sum (W : Grid.Window) (H : Grid.Marks) (k : ℕ) (hk : 1 ≤ (k:ℝ))
    (Δ : ℝ) (hm : HasProducts μ) (ψ : RealTest) (M : ℝ → ℝ) (t : ℝ) :
    U.principal W H k hk Δ hm ψ M t =
      ∫ x in U.region, ∑ n ∈ Finset.range (U.depth t + 2), ∑ j,
        ⟪U.term W H k hk Δ μ ψ M t n j x,probe hm (U.f t) (U.g t) 0⟫ := by
  unfold principal
  congr 1
  funext x
  simp only [← sum_inner]
  congr 1
  have he (n : ℕ) :
      (∑ j, U.term W H k hk Δ μ ψ M t n j x) =
      U.term W H k hk Δ μ ψ M t n 0 x := by simp [term]
  simp_rw [he]
  rw [Finset.sum_range_succ]
  have hf :
      (∑ n ∈ Finset.range (U.depth t + 1), U.term W H k hk Δ μ ψ M t n 0 x) =
        measurement W H k hk (2 ^ U.depth t) Δ (U.a t) x μ ψ 0 := by
    rw [← sum_increment]
    refine Finset.sum_congr rfl fun n hn => ?_
    simp [term, (Finset.mem_range.mp hn).ne]
  rw [hf]
  simp only [term, ↓reduceIte]
  abel

theorem small_end (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ n ∈ Finset.range (U.depth t + 2),
      U.radiusAt t n ∈ Set.Ioo 0 δ := by
  filter_upwards [U.small_radius _ (half_pos hδ)] with t ht n hn
  have hu := (ht (U.depth t) (by simp)).2
  have ha : 0 < (U.a t).val := (U.a t).property
  refine ⟨by unfold radiusAt; positivity, ?_⟩
  have he : U.radiusAt t n ≤ U.radiusAt t (U.depth t + 1) :=
    mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ one_le_two (Nat.le_of_lt_succ (Finset.mem_range.mp hn)))
      (by positivity)
  apply he.trans_lt
  rw [radiusAt, pow_succ, ← mul_assoc]
  exact (lt_div_iff₀ two_pos).mp hu

end Schedule

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net
end
