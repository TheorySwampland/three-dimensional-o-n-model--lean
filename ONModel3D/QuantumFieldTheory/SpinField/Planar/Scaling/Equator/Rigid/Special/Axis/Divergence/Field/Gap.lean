module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Strong
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Explicit
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Cauchy
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical.Jump
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Prediction

/-! The distance of two widths at the cluster law, with the mirror distance
explicit. The constants do not depend on the law. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation Stress
open Collision (State)
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Response (mesh)
open Selection.Observation.Estimate.Discrete
open Selection.Observation.Estimate.Discrete.Change
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair
  (sign flip stride)
open Recovery.Plane.Transport (embed)
open Displacement (InBox)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → shiftSpin
open scoped Topology InnerProductSpace

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {n : ℕ → ℕ}
    {W : Grid.Window} {Y : Grid.Marks} {k : ℕ} {A C γ c H b α κ ρ : ℝ}

private theorem pair_gap (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp₀ : p ≠ 0)
    (hn : Tendsto n atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (n i))) atTop (𝓝 Q))
    (hQ : Q ∈ clusterLaws ν S p)
    (hk₁ : 1 ≤ (k:ℝ)) (hk : 4 ≤ (k:ℝ)) (hρ : 0 < ρ) {ε ε' : Spacing}
    (hM : 1 ≤ depth A ε.val) (hM' : 1 ≤ depth A ε'.val) {B : ℝ} {i j : Fin 3}
    (hb : ∀ᶠ n : ℕ in atTop, InBox ν ⌊ρ*n⌋₊ (fun σ => gap W ν Y k A ε.val ε'.val n σ i j) ∧
      (n:ℝ)^3 * Shell.mirror ν (fun σ => gap W ν Y k A ε.val ε'.val n σ i j) ⌊ρ*n⌋₊ ≤ B) :
    |⟪entry Q W Y k hk₁ (depth A ε.val) ε 0 i j - entry Q W Y k hk₁ (depth A ε'.val) ε' 0 i j,
        entry Q W Y k hk₁ (depth A ε.val) ε (Pi.single 2 (2*ρ)) i j -
          entry Q W Y k hk₁ (depth A ε'.val) ε' (Pi.single 2 (2*ρ)) i j⟫_ℝ| ≤ B^2 := by
  obtain ⟨P,_,π,G,r⟩ := Recovery.Plane.exists_realization hS hl
  let z : Point 2 := Pi.single 2 (2*ρ)
  let v u := stride (2*⌊ρ*n u⌋₊) 2
  have hv₀ : Tendsto (fun u => position (mesh (n u)) 0) atTop (𝓝 0) := by
    have h (b : Spacing) : position b 0 = 0 := by ext; simp [position]
    simp only [h]
    exact tendsto_const_nhds
  have hv : Tendsto (fun u => position (mesh (n u)) (v u)) atTop (𝓝 z) :=
    QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.wall_limit hn hρ
  have lim (e : Spacing) (he : 1 ≤ depth A e.val) {w : ℕ → Site} {x : Point 2}
      (hw : Tendsto (fun u => position (mesh (n u)) (w u)) atTop (𝓝 x)) :=
    strong_entry hν hS hp₀ hn hl hQ W Y k hk₁ hk he r e hw i j
  have ht := ((lim ε hM hv₀).sub (lim ε' hM' hv₀)).inner (𝕜 := ℝ) ((lim ε hM hv).sub (lim ε' hM' hv))
  simp only [← map_sub,LinearIsometry.inner_map_map] at ht
  refine le_of_tendsto ht.abs ?_
  have big (e : Spacing) : ∀ᶠ u in atTop, 4 ≤ (n u:ℝ)*e.val :=
    ((tendsto_natCast_atTop_atTop.comp hn).atTop_mul_const e.property).eventually_ge_atTop 4
  filter_upwards [hn.eventually hb,big ε,big ε'] with u h₃ h₄ h₅
  have hm (w) := report_lp hν W Y k hk hM h₄ w i j
  have hm' (w) := report_lp hν W Y k hk hM' h₅ w i j
  rw [vector_sub (hm _) (hm' _),vector_sub (hm _) (hm' _),
    vector_inner ((hm _).sub (hm' _)) ((hm _).sub (hm' _)),gap_report,gap_report]
  obtain ⟨h₆,h₇⟩ := h₃
  have hc : CubicTensor (gap W ν Y k A ε.val ε'.val (n u)) := by
    have h₁ : CubicTensor (Grid.Net.reading W ν Y k ((n u:ℝ)*ε.val) (depth A ε.val)) := Grid.tensor_cubic _
    have h₂ : CubicTensor (Grid.Net.reading W ν Y k ((n u:ℝ)*ε'.val) (depth A ε'.val)) := Grid.tensor_cubic _
    intro σ q s a b
    simp only [gap,Pi.sub_apply,Matrix.sub_apply]
    rw [h₁ σ q s a b,h₂ σ q s a b,mul_sub]
  have hpair := mirror_pair hν hc h₆
  have he : (∫ σ, ((n u:ℝ)^3 * gap W ν Y k A ε.val ε'.val (n u) (shiftSpin 0 σ) i j) *
      ((n u:ℝ)^3 * gap W ν Y k A ε.val ε'.val (n u) (shiftSpin (v u) σ) i j) ∂ν.toMeasure) =
      sign i * sign j * ((n u:ℝ)^3 *
        Shell.mirror ν (fun σ => gap W ν Y k A ε.val ε'.val (n u) σ i j) ⌊ρ*n u⌋₊)^2 := by
    rw [mul_pow,mul_left_comm,← hpair,← integral_const_mul]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    have h₀ : shiftSpin 0 σ = σ := funext fun y => congrArg σ (zero_add y)
    dsimp only
    rw [h₀]
    ring
  have hs (l : Fin 3) : |sign l| = 1 := by unfold sign; split_ifs <;> norm_num
  rw [he,abs_mul,abs_mul,hs,hs,one_mul,one_mul,abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (mul_nonneg (by positivity) (Shell.mirror_nonneg ..)) h₇ 2

/-- The explicit distance of two widths. One choice of constants serves all
cluster laws and all mirror distances up to one. -/
structure Comparison (ν : State) (W : Grid.Window) (Y : Grid.Marks) (k : ℕ) (hk : 1 ≤ (k:ℝ))
    (A η d B : ℝ) : Prop where
  rate : 0 < η
  rate_le : η ≤ 1
  room : 0 < d
  size : 0 < B
  fine : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ∀ ε : ℝ, 0 < ε → ε^η ≤ d*ρ →
    1 ≤ depth A ε ∧ 102 * (ε * depth A ε) ≤ ρ/32
  gap : ∀ {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {n : ℕ → ℕ}, IsRawField S → p ≠ 0 →
    Tendsto n atTop atTop →
    Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (n i))) atTop (𝓝 Q) → Q ∈ clusterLaws ν S p →
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ∀ ε ε' : Spacing, ε.val^η ≤ d*ρ → ε'.val^η ≤ d*ρ → ∀ i j,
    |⟪entry Q W Y k hk (depth A ε.val) ε 0 i j - entry Q W Y k hk (depth A ε'.val) ε' 0 i j,
      entry Q W Y k hk (depth A ε.val) ε (Pi.single 2 (2*ρ)) i j -
        entry Q W Y k hk (depth A ε'.val) ε' (Pi.single 2 (2*ρ)) i j⟫_ℝ| ≤
      (B * ρ⁻¹^30 * (ε.val^η + ε'.val^η))^2

theorem exists_comparison (hν : IsFreeBoundaryState betaChi ν)
    (hk₁ : 1 ≤ (k:ℝ)) (hk : 4 ≤ (k:ℝ)) (hA : 0 ≤ A) (hp : Parameters α κ)
    (hU : Uniform ν (Grid.Net.reading W ν Y k) A C γ c H b)
    (hr : VaryRoot ν (Grid.Net.reading W ν Y k) α κ A C γ c H b) :
    ∃ η d B : ℝ, Comparison ν W Y k hk₁ A η d B := by
  obtain ⟨η,d,B,hη,hη₁,hd,hB,he⟩ := lattice_explicit (W := W) (Y := Y) hν hk hA hp hU hr
  refine ⟨η,d,B,hη,hη₁,hd,hB,fun ρ hρ hu ε h₁ h₂ => (he ρ hρ hu ε h₁ h₂).1,?_⟩
  intro S p Q n hS hp₀ hn hl hQ ρ hρ hu ε ε' hε hε' i j
  obtain ⟨⟨hM,_⟩,h₁⟩ := he ρ hρ hu ε.val ε.property hε
  obtain ⟨⟨hM',_⟩,h₂⟩ := he ρ hρ hu ε'.val ε'.property hε'
  refine pair_gap hν hS hp₀ hn hl hQ hk₁ hk hρ hM hM' ?_
  filter_upwards [h₁,h₂] with n h₃ h₄
  let F := Change.reading (Grid.Net.reading W ν Y k) (reportScale α κ) A n
  have hs : (fun σ => gap W ν Y k A ε.val ε'.val n σ i j) =
      (fun σ => (F - Grid.Net.reading W ν Y k ((n:ℝ)*ε'.val) (depth A ε'.val)) σ i j) -
        fun σ => (F - Grid.Net.reading W ν Y k ((n:ℝ)*ε.val) (depth A ε.val)) σ i j := by
    funext σ
    simp only [gap,Pi.sub_apply,Matrix.sub_apply]
    ring
  rw [hs]
  refine ⟨(h₄ i j).1.sub (h₃ i j).1,?_⟩
  refine (mul_le_mul_of_nonneg_left (Displacement.sub_le hν (h₄ i j).1 (h₃ i j).1) (by positivity)).trans ?_
  rw [mul_add,mul_add,add_comm]
  exact add_le_add (h₃ i j).2 (h₄ i j).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field
end
