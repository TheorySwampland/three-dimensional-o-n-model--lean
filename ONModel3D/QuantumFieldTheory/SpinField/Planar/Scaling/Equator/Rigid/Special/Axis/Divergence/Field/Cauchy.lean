module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Strong
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Reflect
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical.Jump
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical.Secant
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Prediction

/-! Two widths give nearly the same vector on a mirror at a positive distance.
The bound is taken from the lattice, where both reports are compared with
the same reading. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation Stress
open Collision (State)
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Shear.Net (Space)
open Stress.Fixed.Construction.Response (mesh)
open Selection.Observation.Estimate.Discrete
open Selection.Observation.Estimate.Discrete.Change
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair
  (sign flip stride)
open Recovery.Plane.Transport (embed)
open Displacement (InBox)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → shiftSpin
open scoped Topology InnerProductSpace

theorem vector_sub {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {f g : Ω → ℝ}
    (hf : MemLp f 2 ρ) (hg : MemLp g 2 ρ) : vector ρ f - vector ρ g = vector ρ (f - g) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (vector ρ f) (vector ρ g),vector_ae hf,vector_ae hg,
    vector_ae (hf.sub hg)] with ω h₁ h₂ h₃ h₄
  rw [h₁,h₄,Pi.sub_apply,Pi.sub_apply,h₂,h₃]

/-- The mirror norm of one entry as a pair at two sites. -/
theorem mirror_pair {ν : State} {D : Raw} {i j : Fin 3} {L : ℕ} (hν : IsFreeBoundaryState betaChi ν)
    (hc : CubicTensor D) (hb : InBox ν L fun σ => D σ i j) :
    (∫ σ, D σ i j * D (shiftSpin (stride (2*L) 2) σ) i j ∂ν.toMeasure) =
      sign i * sign j * Shell.mirror ν (fun σ => D σ i j) L ^ 2 := by
  have hs (l : Fin 3) : sign l * sign l = 1 := by unfold sign; split_ifs <;> norm_num
  rw [Shell.mirror_sq hν hb.measurable hb.memLp hb.dependsOn le_rfl,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  have h := Pair.reflected_atom hc σ L 0 i j
  have h₀ (τ : SpinConfiguration 2) : shiftSpin 0 τ = τ := funext fun y => congrArg τ (zero_add y)
  have h₁ : flip 0 = 0 := by
    have h := Pair.flip_add 0 0
    rwa [add_zero,left_eq_add] at h
  rw [h₀,h₁,add_zero] at h
  refine Eq.trans ?_ (congrArg (fun t => sign i * sign j * (D σ i j * t)) h).symm
  dsimp only
  linear_combination -(D σ i j * D (shiftSpin (stride (2*L) 2) σ) i j) *
    (sign j * sign j * hs i + hs j)

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {n : ℕ → ℕ}
    {W : Grid.Window} {Y : Grid.Marks} {k : ℕ} {A C γ c H b α κ ρ : ℝ}

/-- The difference of two lattice reports, of widths ε and ε'. -/
private def gap (W : Grid.Window) (ν : State) (Y : Grid.Marks) (k : ℕ) (A : ℝ) (ε ε' : ℝ) (n : ℕ) : Raw :=
  Grid.Net.reading W ν Y k ((n:ℝ)*ε) (depth A ε) - Grid.Net.reading W ν Y k ((n:ℝ)*ε') (depth A ε')

private theorem gap_report (A ε ε' : ℝ) (n : ℕ) (v : Site) (i j : Fin 3) :
    report W ν Y k (depth A ε) ε n v i j - report W ν Y k (depth A ε') ε' n v i j =
      fun σ => (n:ℝ)^3 * gap W ν Y k A ε ε' n (shiftSpin v σ) i j := by
  funext σ
  simp only [Pi.sub_apply,report,gap,Matrix.sub_apply,mul_sub]

private theorem gap_mirror (hν : IsFreeBoundaryState betaChi ν)
    (hk : 4 ≤ (k:ℝ)) (hA : 0 ≤ A) (hp : Parameters α κ)
    (hU : Uniform ν (Grid.Net.reading W ν Y k) A C γ c H b)
    (hr : VaryRoot ν (Grid.Net.reading W ν Y k) α κ A C γ c H b)
    (hρ : 0 < ρ) (hu : ρ ≤ 1) :
    ∃ δ B : ℝ, 0 < δ ∧ 0 < B ∧ ∃ s ∈ 𝓝[>] (0:ℝ), ∀ ε ∈ s, ∀ ε' ∈ s, ∀ᶠ n : ℕ in atTop, ∀ i j,
      InBox ν ⌊ρ*n⌋₊ (fun σ => gap W ν Y k A ε ε' n σ i j) ∧
      (n:ℝ)^3 * Shell.mirror ν (fun σ => gap W ν Y k A ε ε' n σ i j) ⌊ρ*n⌋₊ ≤
        (B * ε^δ + ε) + (B * ε'^δ + ε') := by
  obtain ⟨δ,B,hδ,hB,he⟩ := lattice_width hν hk hA hp hU hr hρ hu
  refine ⟨δ,B,hδ,hB,_,he,fun ε h₁ ε' h₂ => ?_⟩
  filter_upwards [h₁,h₂] with n h₃ h₄ i j
  let F := Change.reading (Grid.Net.reading W ν Y k) (reportScale α κ) A n
  have hs : (fun σ => gap W ν Y k A ε ε' n σ i j) =
      (fun σ => (F - Grid.Net.reading W ν Y k ((n:ℝ)*ε') (depth A ε')) σ i j) -
        fun σ => (F - Grid.Net.reading W ν Y k ((n:ℝ)*ε) (depth A ε)) σ i j := by
    funext σ
    simp only [gap,Pi.sub_apply,Matrix.sub_apply]
    ring
  rw [hs]
  refine ⟨(h₄ i j).1.sub (h₃ i j).1,?_⟩
  refine (mul_le_mul_of_nonneg_left (Displacement.sub_le hν (h₄ i j).1 (h₃ i j).1) (by positivity)).trans ?_
  rw [mul_add,add_comm]
  exact add_le_add (h₃ i j).2 (h₄ i j).2

/-- The vectors of two widths differ little on the mirror at distance ρ. -/
theorem entry_gap (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp₀ : p ≠ 0)
    (hn : Tendsto n atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (n i))) atTop (𝓝 Q))
    (hQ : Q ∈ clusterLaws ν S p)
    (hk₁ : 1 ≤ (k:ℝ)) (hk : 4 ≤ (k:ℝ)) (hA : 0 ≤ A) (hp : Parameters α κ)
    (hU : Uniform ν (Grid.Net.reading W ν Y k) A C γ c H b)
    (hr : VaryRoot ν (Grid.Net.reading W ν Y k) α κ A C γ c H b)
    (hρ : 0 < ρ) (hu : ρ ≤ 1) :
    ∃ δ B : ℝ, 0 < δ ∧ 0 < B ∧ ∀ᶠ s in (𝓝[>] (0:ℝ)).smallSets, ∀ ε ε' : Spacing, ε.val ∈ s → ε'.val ∈ s →
      ∀ i j, |⟪entry Q W Y k hk₁ (depth A ε.val) ε 0 i j - entry Q W Y k hk₁ (depth A ε'.val) ε' 0 i j,
        entry Q W Y k hk₁ (depth A ε.val) ε (Pi.single 2 (2*ρ)) i j -
          entry Q W Y k hk₁ (depth A ε'.val) ε' (Pi.single 2 (2*ρ)) i j⟫_ℝ| ≤
        ((B * ε.val^δ + ε.val) + (B * ε'.val^δ + ε'.val))^2 := by
  obtain ⟨δ,B,hδ,hB,s₀,hs₀,hb⟩ := gap_mirror (W := W) (Y := Y) hν hk hA hp hU hr hρ hu
  refine ⟨δ,B,hδ,hB,?_⟩
  have hsmall : {t : ℝ | 1 ≤ depth A t} ∈ 𝓝[>] (0:ℝ) := by
    filter_upwards [Response.Coarse.positive,Response.Coarse.small] with t h₁ h₂
    exact depth_one hA h₁ h₂
  refine Filter.eventually_smallSets.mpr ⟨_,Filter.inter_mem hs₀ hsmall,fun s hs ε ε' hε hε' i j => ?_⟩
  obtain ⟨h₁,hM⟩ := hs hε
  obtain ⟨h₂,hM'⟩ := hs hε'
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
  filter_upwards [hn.eventually (hb ε h₁ ε' h₂),big ε,big ε'] with u h₃ h₄ h₅
  have hm (w) := report_lp hν W Y k hk hM h₄ w i j
  have hm' (w) := report_lp hν W Y k hk hM' h₅ w i j
  rw [vector_sub (hm _) (hm' _),vector_sub (hm _) (hm' _),
    vector_inner ((hm _).sub (hm' _)) ((hm _).sub (hm' _)),gap_report,gap_report]
  obtain ⟨h₆,h₇⟩ := h₃ i j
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field
end
