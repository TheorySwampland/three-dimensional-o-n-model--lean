module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Leading

/-!
# Canonical normalization by one distant leg

The two-point normalization reads off each coefficient separately
at a fixed unit point. Similarity covariance then gives its limit
along every nonzero ray at infinity.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd

open Critical Critical.Interaction Scaling NonGaussian Filter MeasureTheory
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}
open Fold (anchor anchor_ne)

variable {n m : ℕ} {x : Config 2 n} {y : Config 2 m}

def single (i : Fin 2) : Fin 1 → Fin 2 := fun _ => i

def site (y : Point 2) : Config 2 1 := fun _ => y

theorem single_distinct {y : Point 2} (hy : y ≠ 0) :
    Function.Injective (Fin.cons 0 (site y)) := by
  rw [show Fin.cons 0 (site y) = ![0,y] by funext i; fin_cases i <;> rfl]
  exact Matrix.injective_pair_iff_ne.mpr hy.symm

def coefficient (K : Kernel 2) (Δ : ℝ) (l : Fin n → Fin 2) (x : Config 2 n)
    (i : Fin 2) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) fun s => s ^ (((n:ℝ)-1) * Δ) *
    K (1+n) (Fin.append (single i) l) (Fin.append (site anchor) ((s • ·) ∘ x))

theorem single_sum (hn : UnitTwoPoint K Δ) (a : Fin 2 → ℝ) (i : Fin 2)
    {u : Point 2} (hu : u ≠ 0) :
    (∑ j : Fin 2, a j * K (1+1) (Fin.append (single i) (single j)) (Fin.append (site u) (site 0))) =
      a i * Critical.Interaction.radius u ^ (-2 * Δ) := by
  have hl (j : Fin 2) : Fin.append (single i) (single j) = ![i,j] := by
    funext j
    fin_cases j <;> rfl
  have he : Fin.append (site u) (site 0) = ![u,0] := by
    funext j
    fin_cases j <;> rfl
  have hp (j : Fin 2) : K (1 + 1) (Fin.append (single i) (single j)) (Fin.append (site u) (site 0)) =
      (if i = j then Critical.Interaction.radius u ^ (-2 * Δ) else 0) := by
    erw [hl,he, hn i j u 0 hu]
    rw [sub_zero]
    rfl
  simp only [hp,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

theorem Full.canonical (h : Full K Δ) (hk : UnitTwoPoint K Δ)
    (l : Fin n → Fin 2) (hn : _root_.Odd n) (hx : Function.Injective x)
    (k : Fin m → Fin 2) (hy : Function.Injective (Fin.cons 0 y)) :
    Tendsto (fun s : ℝ => s ^ (((n:ℝ)-1) * Δ) *
      K (m+n) (Fin.append k l) (Fin.append y ((s • ·) ∘ x))) (𝓝[>] 0)
      (𝓝 (∑ i : Fin 2, coefficient K Δ l x i *
        K (m+1) (Fin.append k (single i)) (Fin.append y (site 0)))) := by
  obtain ⟨a,ha⟩ := h n l x hn hx
  have he : coefficient K Δ l x = a := by
    funext i
    have hs := ha 1 (single i) (site anchor) (single_distinct anchor_ne)
    have hh := single_sum hk a i anchor_ne
    have h₀ : Critical.Interaction.radius anchor = 1 := by
      norm_num [Critical.Interaction.radius,anchor,Fin.sum_univ_three,Pi.single_apply]
    rw [h₀,Real.one_rpow,mul_one] at hh
    exact hs.limUnder_eq.trans hh
  rw [he]
  exact ha m k y hy

theorem Full.ray (h : Full K Δ) (hk : UnitTwoPoint K Δ) (hc : Conformal K Δ)
    (l : Fin n → Fin 2) (hn : _root_.Odd n) (hx : Function.Injective x)
    (i : Fin 2) {u : Point 2} (hu : u ≠ 0) :
    Tendsto (fun r : ℝ => r ^ (2 * Δ) *
      K (1+n) (Fin.append (single i) l) (Fin.append (site (r • u)) x)) atTop
      (𝓝 (coefficient K Δ l x i * Critical.Interaction.radius u ^ (-2 * Δ))) := by
  have hs := h.canonical hk l hn hx (single i) (single_distinct hu)
  erw [single_sum hk (coefficient K Δ l x) i hu] at hs
  refine (hs.comp tendsto_inv_atTop_nhdsGT_zero).congr' ?_
  filter_upwards [eventually_gt_atTop 0,
    tendsto_inv_atTop_nhdsGT_zero.eventually (distinct_word hx (single_distinct hu))] with r hr hi
  let q := Fin.append (site u) ((r⁻¹ • ·) ∘ x)
  have hd := (hc _ (Fin.append (single i) l) q hi).1 1 0 r (by simp) hr
  have he : (fun j => r • (1 : Tensor).mulVec (q j) + 0) = Fin.append (site (r • u)) x := by
    funext j
    cases j using Fin.addCases <;>
      simp [q,Fin.append_left,Fin.append_right,site,hr.ne']
  rw [he] at hd
  dsimp only [Function.comp_apply]
  rw [hd,← mul_assoc,← Real.rpow_add hr,Real.inv_rpow hr.le,← Real.rpow_neg hr.le]
  have hh : 2*Δ + -((1+n:ℕ):ℝ) * Δ = -(((n:ℝ)-1)*Δ) := by push_cast; ring
  rw [hh]

theorem full_of_conformal (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) : Full K Δ := by
  obtain ⟨_,_,hc⟩ := Charge.exists_channel hν hS h
  exact full_of_channel hc h.primary (fun m l y hy => (h.analytic m l y hy).continuousAt)
    (by linarith only [h.lower])

theorem leading_of_conformal (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) : Leading K Δ :=
  (full_of_conformal hν hS h).leading

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd
end
