module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.MirrorEdge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Wick.Norm

/-! The radial norm of a magnetic word with one arbitrary nearest leg.
For even length the bound is independent of the stress center and of
the magnification scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology

open QFTInfra.CFT
open Critical.Interaction hiding radius
open Scaling NonGaussian NonGaussian.Pairing
open QFTInfra.Field.CorrelationFunction

namespace Insertion.Wick

open Radial
open Scaling.Collision (powerKernel)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
  {G : ScalarStressKernel 2 (Fin 2)} {n : ℕ} {r : ℝ}
  {x : Point 2} {y : Config 2 n} {a : Fin n} {e : Equiv.Perm (Fin n)}

theorem magnetic_odd (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ho : n % 2 = 1)
    (l : Fin n → Fin 2) (hy : Function.Injective y) : K n l y = 0 := by
  obtain ⟨h₀, h₁⟩ := kernel hν hS h l y hy
  rw [pairSum_odd _ _ (by simpa using ho)] at h₁
  exact le_antisymm h₁ h₀

theorem magnetic_majorant (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hG : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      G m (.inl ∘ l) z = K m l z)
    (hn : n % 2 = 0) (hr : 1 ≤ r) (l : Fin n → Fin 2)
    (ha : Nearest x y a) (he : Last e a) (hy : Function.Injective y)
    (hd : ∀ i, 2 ≤ r * radius (y i - x)) :
    ((r ^ Δ) ^ n) ^ 2 * majorant G Δ l (magnify r (x,y)) ≤
      (magneticCount Δ n * magneticWeight Δ e y) ^ 2 := by
  let v := magnify r (x,y)
  let L := Fin.append l l
  let C := sameColor L fun i j => powerKernel Δ (doubled v i) (doubled v j)
  let b := factors Δ r v
  let d := doubledPrice Δ e y
  have hr' := zero_lt_one.trans_le hr
  have hΔ : 0 < Δ := by linarith [h.lower]
  have hi := external_distinct (magnify_injective hr' (p := (x,y)) hy) (exterior hr' hd)
  have hread : spin G (n+n) L (doubled v) = K (n+n) L (doubled v) :=
    hG (n+n) L _ hi
  have hk : spin G (n+n) L (doubled v) ≤ pairSum C Finset.univ :=
    hread.trans_le (kernel hν hS h L (doubled v) hi).2
  have hC : ∀ i j, 0 ≤ C i j := by
    intro i j
    unfold C sameColor powerKernel
    split
    · exact Real.rpow_nonneg (Real.sqrt_nonneg _) _
    exact le_rfl
  have hb : ∀ i, 0 ≤ b i := factors_nonneg Δ hr' v
  have hD : ∀ i, 0 ≤ d i := doubledPrice_nonneg Δ e y
  have hR : 1 ≤ r ^ (2 * Δ) := Real.one_le_rpow hr (by positivity)
  have hE (i j) (hij : i < j) : b i * b j * C i j ≤
      (r ^ (2 * Δ)) ^ Parity.edge (firstCopy n) (nearPair a) i j * (d i * d j) := by
    unfold C sameColor
    split
    · exact mirror_edge hΔ hr' ha he hy hd i j hij
    rw [mul_zero]
    exact mul_nonneg (by positivity) (mul_nonneg (hD i) (hD j))
  calc
    _ = (∏ i, factors Δ r v i) * spin G (n+n) L (doubled v) := by
      rw [product_factors, mul_assoc]
      rfl
    _ ≤ (∏ i, b i) * pairSum C Finset.univ :=
      mul_le_mul_of_nonneg_left hk (Finset.prod_nonneg fun i _ => hb i)
    _ ≤ _ := (Parity.estimate_even (firstCopy n) (nearPair a) (nearPair_card a).le
      (by rwa [firstCopy_card]) hR hC hb hD hE).trans_eq (product_price Δ e y)

theorem split_zero_of_odd (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hG : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      G m (.inl ∘ l) z = K m l z)
    (hg : G.IsConformal (fun _ => Δ)) (ho : n % 2 = 1) (hr : 0 < r)
    {t : ℝ} (ht : 0 < t) (ht' : r*t < 1)
    (l : Fin n → Fin 2) (hy : Function.Injective y)
    (hd : ∀ i, 2 ≤ r * radius (y i - x)) (A : Tensor) (B : ℝ) :
    splitStress G Δ B t A x (.inl ∘ l) y = 0 := by
  have hv := exterior hr hd
  rw [normalized_split hg hr ht ht' A B l (x,y) hy hv]
  let v := magnify r (x,y)
  have he (k : Fin 3) (s : Bool) (i : Fin 2) :
      G (n+2) (Fin.cons (.inl i) (Fin.cons (.inl i) (.inl ∘ l)))
        (Fin.cons ((r*t) • faceDirection k s) (Fin.cons (-((r*t) • faceDirection k s)) v)) = 0 := by
    have hinj := split_distinct (magnify_injective hr (p := (x,y)) hy)
      (fun i => ht'.trans (hv i)) (mul_pos hr ht) k s
    have hk := (hG (n+2) (Fin.cons i (Fin.cons i l)) _ hinj).trans
      (magnetic_odd hν hS h (by omega) _ hinj)
    simpa only [Fin.comp_cons] using hk
  change _ * splitStress G Δ B (r*t) A 0 (.inl ∘ l) v = 0
  simp only [splitStress, zero_add, zero_sub, he, Finset.sum_const_zero, mul_zero]

end Insertion.Wick

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
