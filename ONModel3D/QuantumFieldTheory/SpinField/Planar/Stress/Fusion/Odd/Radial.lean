module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Statement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.EstimateState

/-!
# The lowest magnetic energy from the leading odd channel

For a fixed odd word subtract the predicted combination of two
single-leg words at an interior point. The normalized orbit of the
difference tends weakly to zero on the original word and the two
subtracted words. Its norm squared is exactly the same residual
pairing at the squared scale, which gives strong convergence directly.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd

open Critical Scaling NonGaussian Filter MeasureTheory
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Insertion.Radial
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ t : ℝ}
    {G : ScalarStressKernel 2 (Fin 2)}

namespace Layer

def normalized (G : ScalarStressKernel 2 (Fin 2)) (Δ t : ℝ) : Space G Δ →L[ℝ] Space G Δ :=
  (t ^ Δ)⁻¹ • flow G Δ t

theorem eventually_unit : ∀ᶠ s : ℝ in 𝓝[>] 0, UnitRadius s := by
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs using ⟨hs.1,hs.2.le⟩

theorem inner_normalized (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    {x : Space G Δ} (hx : Eigen G Δ Δ x) (v : Space G Δ) (ht : UnitRadius t) :
    ⟪x,normalized G Δ t v⟫_ℝ = ⟪x,v⟫_ℝ := by
  rw [normalized, smul_apply,real_inner_smul_right,← flow_symm hc hb ht,
    hx t ht, real_inner_smul_left, inv_mul_cancel_left₀ (Real.rpow_pos_of_pos ht.1 _).ne']

theorem norm_square (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (v : Space G Δ) (ht : UnitRadius t) :
    ‖normalized G Δ t v‖^2 = ⟪v,normalized G Δ (t*t) v⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [normalized,smul_apply, real_inner_smul_left,real_inner_smul_right,
    flow_inner hc hb ht ht,Real.mul_rpow ht.1.le ht.1.le,mul_inv]
  ring

theorem strong_zero (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    {v : Space G Δ}
    (hv : Tendsto (fun s => ⟪v,normalized G Δ s v⟫_ℝ) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun s => normalized G Δ s v) (𝓝[>] 0) (𝓝 0) := by
  have hm : Tendsto (fun s : ℝ => s*s) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [zero_mul] using
        (show Continuous (fun s : ℝ => s*s) by fun_prop).continuousWithinAt
          (x := 0) (s := Set.Ioi 0) |>.tendsto
    · filter_upwards [eventually_unit] with s hs using mul_pos hs.1 hs.1
  have he := (hv.comp hm).sqrt
  rw [Real.sqrt_zero] at he
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine he.congr' ?_
  filter_upwards [eventually_unit] with s hs
  exact (congrArg Real.sqrt (norm_square hc hb v hs).symm).trans
    (Real.sqrt_sq (norm_nonneg _))

theorem annihilate (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    {x v : Space G Δ} (hx : Eigen G Δ Δ x)
    (hv : Tendsto (fun s => ⟪v,normalized G Δ s v⟫_ℝ) (𝓝[>] 0) (𝓝 0)) :
    ⟪x,v⟫_ℝ = 0 := by
  have he := (tendsto_const_nhds (x := x)).inner (𝕜 := ℝ) (strong_zero hc hb hv)
  rw [inner_zero_right] at he
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) he
  filter_upwards [eventually_unit] with s hs using (inner_normalized hc hb hx v hs).symm

theorem centered_outer (b : Word) :
    Function.Injective (Fin.cons (0:Point 2) b.outer) := by
  refine Fin.cons_injective_iff.mpr ⟨?_,b.outer_distinct⟩
  rintro ⟨i,hi⟩
  exact inv_ne (b.nonzero i) hi

theorem normalized_read (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (hb : BoundedOrbit (magneticExtension K) Δ) (a b : Word) (ht : UnitRadius t) :
    ⟪vector (magneticExtension K) Δ b,
      normalized (magneticExtension K) Δ t (vector (magneticExtension K) Δ a)⟫_ℝ =
      (b.scale Δ)⁻¹ * (t ^ (((a.length:ℝ)-1)*Δ) *
        K (b.length+a.length) (Fin.append b.label a.label)
          (Fin.append b.outer ((t • ·) ∘ a.point))) := by
  rw [normalized,smul_apply,flow_vector hc hb ht,orbit,scaled,
    real_inner_smul_right, real_inner_smul_right, vector_eq_state,
    inner_state hc b.label b.good a.label (a.good.shrink ht.1 ht.2)]
  change (t^Δ)⁻¹ * (energy Δ a.length t * ((b.scale Δ)⁻¹ *
    magneticExtension K (b.length+a.length) (.inl ∘ Fin.append b.label a.label)
      (Fin.append b.outer ((t • ·) ∘ a.point)))) = _
  have he : t ^ (((a.length:ℝ)-1)*Δ) = energy Δ a.length t * (t^Δ)⁻¹ := by
    rw [sub_mul, one_mul,Real.rpow_sub ht.1,energy_eq Δ _ ht.1,div_eq_mul_inv]
  rw [he, magneticExtension_spin K (b.length+a.length) (Fin.append b.label a.label)]
  ring_nf
  rfl

def readZero (K : Kernel 2) (b : Word) (i : Fin 2) :=
  K (b.length+1) (Fin.append b.label (fun _ : Fin 1 => i))
    (Fin.append b.outer (fun _ : Fin 1 => 0))

def one (x : Point 2) (hx : x ≠ 0) (hx' : radius x < 1) (i : Fin 2) : Word where
  length := 1
  label := fun _ => i
  point := fun _ => x
  distinct := fun _ _ _ => Subsingleton.elim _ _
  nonzero _ := hx
  inside _ := hx'

theorem one_limit (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (hb : BoundedOrbit (magneticExtension K) Δ)
    (hk : ∀ m l y, Function.Injective y → AnalyticAt ℝ (K m l) y)
    (x : Point 2) (hx : x ≠ 0) (hx' : radius x < 1) (i : Fin 2) (b : Word) :
    Tendsto (fun s => ⟪vector (magneticExtension K) Δ b,
      normalized (magneticExtension K) Δ s
        (vector (magneticExtension K) Δ (one x hx hx' i))⟫_ℝ)
        (𝓝[>] 0) (𝓝 ((b.scale Δ)⁻¹ * readZero K b i)) := by
  let y (s : ℝ) : Config 2 (b.length+1) := Fin.append b.outer (fun _ : Fin 1 => s • x)
  have hc' : Continuous y := by
    refine continuous_pi fun j => ?_
    cases j using Fin.addCases with
    | left j => simp only [y, Fin.append_left]; exact continuous_const
    | right j => simp only [y, Fin.append_right]; fun_prop
  have hy : Function.Injective (Fin.append b.outer (fun _ : Fin 1 => (0 : Point 2))) :=
    Fin.append_injective_iff.mpr ⟨b.outer_distinct, fun _ _ _ => Subsingleton.elim _ _,
      fun j _ => inv_ne (b.nonzero j)⟩
  have hy' : Tendsto y (𝓝[>] 0)
      (𝓝 (Fin.append b.outer (fun _ : Fin 1 => (0 : Point 2)))) := by
    simpa only [y, zero_smul] using
      ((hc'.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  have hm := ((hk _ (Fin.append b.label (fun _ : Fin 1 => i)) _ hy).continuousAt.tendsto.comp
    hy').const_mul (b.scale Δ)⁻¹
  refine hm.congr' ?_
  filter_upwards [eventually_unit] with s hs
  rw [normalized_read hc hb _ _ hs]
  simp only [one,Nat.cast_one,sub_self,zero_mul,Real.rpow_zero,one_mul]
  rfl

def remainder (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (a : Word)
    (c : Fin 2 → ℝ) (d : Fin 2 → Word) : Space G Δ :=
  vector G Δ a - ∑ i, c i • vector G Δ (d i)

theorem subtract (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (hb : BoundedOrbit (magneticExtension K) Δ)
    (hk : ∀ m l y, Function.Injective y → AnalyticAt ℝ (K m l) y)
    (a : Word) (c : Fin 2 → ℝ)
    (x : Point 2) (hx : x ≠ 0) (hx' : radius x < 1) (b : Word)
    (h : Tendsto (fun s : ℝ => s ^ (((a.length:ℝ)-1) * Δ) *
      K (b.length+a.length) (Fin.append b.label a.label)
        (Fin.append b.outer ((s • ·) ∘ a.point))) (𝓝[>] 0)
      (𝓝 (∑ i, c i * readZero K b i))) :
    Tendsto (fun s => ⟪vector (magneticExtension K) Δ b, normalized (magneticExtension K) Δ s
      (remainder (magneticExtension K) Δ a c (one x hx hx'))⟫_ℝ) (𝓝[>] 0) (𝓝 0) := by
  have hl := h.const_mul (b.scale Δ)⁻¹
  have hu := tendsto_finsetSum Finset.univ (fun i _ =>
    (one_limit hc hb hk x hx hx' i b).const_mul (c i))
  have he : (b.scale Δ)⁻¹ * (∑ i, c i * readZero K b i) =
      ∑ i, c i * ((b.scale Δ)⁻¹ * readZero K b i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have hm := hl.sub hu
  rw [he,sub_self] at hm
  refine hm.congr' ?_
  filter_upwards [eventually_unit] with s hs
  simp only [remainder,map_sub,map_sum,map_smul,inner_sub_right,inner_sum,
    real_inner_smul_right, normalized_read hc hb a b hs]

theorem cancel (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    {v : Space G Δ} (hv : Eigen G Δ Δ v) (a : Word)
    (c : Fin 2 → ℝ) (d : Fin 2 → Word) (hd : ∀ i, ⟪v,vector G Δ (d i)⟫_ℝ = 0)
    (h : ∀ b : Word, Tendsto (fun s => ⟪vector G Δ b,
      normalized G Δ s (remainder G Δ a c d)⟫_ℝ) (𝓝[>] 0) (𝓝 0)) :
    ⟪v,vector G Δ a⟫_ℝ = 0 := by
  have he : Tendsto (fun s => ⟪remainder G Δ a c d,
      normalized G Δ s (remainder G Δ a c d)⟫_ℝ) (𝓝[>] 0) (𝓝 0) := by
    have hu := tendsto_finsetSum Finset.univ (fun i _ => (h (d i)).const_mul (c i))
    have ht := (h a).sub hu
    simp only [mul_zero,Finset.sum_const_zero,sub_zero] at ht
    simpa only [remainder,inner_sub_left,sum_inner,real_inner_smul_left] using ht
  simpa only [remainder,inner_sub_right,inner_sum,real_inner_smul_right,hd,
    mul_zero,Finset.sum_const_zero,sub_zero] using annihilate hc hb hv he

end Layer

theorem Leading.simple (hf : Leading K Δ) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M W K Δ) :
    Simple K Δ := by
  have hc := magneticExtension_conformal hν hS h
  have hb := boundedOrbit hν hS h
    (fun m l x _ => congrFun (magneticExtension_spin K m l) x) hc
  intro v hv he ho
  apply inner_vector_ext
  intro a
  rw [inner_zero_left]
  rcases Nat.even_or_odd a.length with ha|ha
  · exact he a ha
  obtain ⟨c,hc'⟩ := hf a.length a.label a.point ha
    (Fin.cons_injective_iff.mpr ⟨fun ⟨i,e⟩ => a.nonzero i e,a.distinct⟩)
  have hpos : 0 < a.length := by obtain ⟨k,hk⟩ := ha; omega
  let j : Fin a.length := ⟨0,hpos⟩
  refine Layer.cancel hc hb hv a c (Layer.one (a.point j) (a.nonzero j) (a.inside j))
    (fun i => ho _ rfl) ?_
  intro b
  exact Layer.subtract hc hb h.analytic a c _ _ _ b (hc' _ b.label b.outer (Layer.centered_outer b))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd
end
