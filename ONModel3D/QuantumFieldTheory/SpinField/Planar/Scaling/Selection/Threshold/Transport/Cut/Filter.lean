module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Transport.Cut.Basis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Fiber
public import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Tactic.Linarith

/-! Approximate a spectral window by a single real polynomial for all
heat operators. Its output is a finite linear combination of iterates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Transport.Cut

open Module.End Set
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : E →L[ℝ] E} {f g : ℝ → ℝ} {u v w : E}

theorem Heat.power_inner (h : Heat T) (n : ℕ) (x y : E) :
    ⟪(T ^ n) x,y⟫_ℝ = ⟪x,(T ^ n) y⟫_ℝ := by
  have hs := h.symmetric.pow n
  rw [← ContinuousLinearMap.toLinearMap_pow] at hs
  exact hs x y

theorem Acts.power (hw : Acts T f u w) (h : Heat T) (n : ℕ) :
    Acts T (fun t => t ^ n * f t) u ((T ^ n) w) := by
  intro t e he
  have ht : T e = t • e := mem_eigenspace_iff.mp he
  have hp : (T ^ n) e = t ^ n • e := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ']
      change T ((T ^ n) e) = _
      rw [ih,map_smul,ht,smul_smul,pow_succ]
  rw [h.power_inner,hp,real_inner_smul_right,hw t e he,mul_assoc]

theorem Acts.shift (hw : Acts T f u w) (h : Heat T) (r : ℝ) :
    Acts T (fun t => (t - r) * f t) u (T w - r • w) := by
  intro t e he
  have ht : T e = t • e := mem_eigenspace_iff.mp he
  have hs : ⟪T w,e⟫_ℝ = ⟪w,T e⟫_ℝ := h.symmetric w e
  rw [inner_sub_left,hs,ht,real_inner_smul_left,real_inner_smul_right,hw t e he]
  ring

def evaluate (T : E →L[ℝ] E) (P : Polynomial ℝ) (u : E) : E :=
  ∑ n ∈ Finset.range (P.natDegree + 1), P.coeff n • ((T ^ n) u)

theorem Heat.evaluate (h : Heat T) (P : Polynomial ℝ) (u : E) :
    Acts T P.eval u (Cut.evaluate T P u) := by
  have hu : Acts T (fun _ => 1) u u := fun _ _ _ => (one_mul _).symm
  intro t e he
  change ⟪Cut.evaluate T P u,e⟫_ℝ = P.eval t * ⟪u,e⟫_ℝ
  rw [Cut.evaluate,sum_inner,Polynomial.eval_eq_sum_range,Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [real_inner_smul_left,hu.power h n t e he]
  simp only [mul_one,mul_assoc]

theorem Acts.approximate (hw : Acts T f u w) (h : Heat T) {ε : ℝ} (he : 0 ≤ ε)
    {P : Polynomial ℝ} (hp : ∀ t ∈ Icc (-1 : ℝ) 1, |P.eval t - f t| < ε) :
    ‖evaluate T P u - w‖ ≤ ε * ‖u‖ := by
  refine Acts.norm_le (T := T) (f := fun t => P.eval t - f t) ?_ h he
    (fun t ht => (hp t ht).le)
  intro t e ht
  rw [inner_sub_left,h.evaluate P u t e ht,hw t e ht,sub_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Transport.Cut
end
end

/-! A finite heat band suffices to construct the spectral cutoff.
Only the restriction to this one band is diagonalized. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Transport.Cut

open Module.End Set
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : E →L[ℝ] E} {f : ℝ → ℝ} {V : Submodule ℝ E}

/-- The support condition concerns only actual eigenvalues. -/
structure FilterMap (T : E →L[ℝ] E) (V : Submodule ℝ E) (f : ℝ → ℝ)
    (A : E →L[ℝ] E) : Prop where
  mem : ∀ u, A u ∈ V
  eigen : ∀ t, ∀ e ∈ eigenspace T.toLinearMap t, A e = f t • e
  acts : ∀ u, Acts T f u (A u)

theorem Heat.filter [FiniteDimensional ℝ V] (h : Heat T)
    (hv : ∀ x ∈ V, T.toLinearMap x ∈ V)
    (hs : ∀ t, f t ≠ 0 → eigenspace T.toLinearMap t ≤ V) :
    ∃ A : E →L[ℝ] E, FilterMap T V f A := by
  let H := h.symmetric.restrict_invariant hv
  let b := H.eigenvectorBasis rfl
  let d := H.eigenvalues rfl
  let v (i) : E := (b i).val
  have he (i) : v i ∈ eigenspace T.toLinearMap (d i) :=
    mem_eigenspace_iff.mpr (congrArg Subtype.val (H.apply_eigenvectorBasis rfl i))
  let A : E →L[ℝ] E := ∑ i, f (d i) • InnerProductSpace.rankOne ℝ (v i) (v i)
  have ha (x) : A x = ∑ i, f (d i) • (⟪v i,x⟫_ℝ • v i) := by
    simp only [A,sum_apply,smul_apply,
      InnerProductSpace.rankOne_apply]
  have hw (t) (e : E) (ht : e ∈ eigenspace T.toLinearMap t) : A e = f t • e := by
    calc
      A e = f t • ∑ i, ⟪v i,e⟫_ℝ • v i := by
        rw [ha,Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hd : d i = t
        · rw [hd]
        have hz : ⟪v i,e⟫_ℝ = 0 :=
          h.symmetric.orthogonalFamily_eigenspaces hd ⟨_,he i⟩ ⟨_,ht⟩
        rw [hz,zero_smul,smul_zero,smul_zero]
      _ = f t • e := by
        by_cases hf : f t = 0
        · rw [hf,zero_smul,zero_smul]
        have hb := congrArg V.subtype (b.sum_repr' ⟨e,hs t hf ht⟩)
        rw [map_sum] at hb
        simp only [map_smul] at hb
        exact congrArg (fun z => f t • z) hb
  refine ⟨A,fun u => ?_,hw,fun u t e ht => ?_⟩
  · rw [ha]
    exact V.sum_mem fun i _ => V.smul_mem _ (V.smul_mem _ (b i).property)
  · calc
      ⟪A u,e⟫_ℝ = ⟪u,A e⟫_ℝ := by
        rw [ha,ha,inner_sum,sum_inner]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,
          real_inner_smul_right,real_inner_comm u (v i),mul_comm ⟪u,v i⟫_ℝ]
      _ = _ := by rw [hw t e ht,real_inner_smul_right]

theorem band_invariant (T : E →L[ℝ] E) (L : ℝ) :
    ∀ x ∈ band T L, T.toLinearMap x ∈ band T L := by
  suffices h : band T L ≤ (band T L).comap T.toLinearMap from fun _ hx => h hx
  refine iSup_le fun d x hx => ?_
  change T.toLinearMap x ∈ band T L
  rw [mem_eigenspace_iff.mp hx]
  exact (band T L).smul_mem _ (level_le_band d.property hx)

theorem band_support (T : E →L[ℝ] E) {L t : ℝ} (ht : Real.exp (-L) ≤ t) :
    eigenspace T.toLinearMap t ≤ band T L := by
  have hp := (Real.exp_pos _).trans_le ht
  have hd := Real.log_le_log (Real.exp_pos _) ht
  rw [Real.log_exp] at hd
  have h := level_le_band (T := T) (show -Real.log t ≤ L from neg_le.mp hd)
  simpa only [level,neg_neg,Real.exp_log hp] using h

theorem Heat.filter_band {L : ℝ} [FiniteDimensional ℝ (band T L)] (h : Heat T)
    (hs : ∀ t, f t ≠ 0 → Real.exp (-L) ≤ t) :
    ∃ A : E →L[ℝ] E, FilterMap T (band T L) f A :=
  h.filter (band_invariant T L) fun t ht => band_support T (hs t ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Transport.Cut
end
end

/-! Pairings of spectrally filtered preparations vary continuously
without identifications between different Hilbert spaces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Transport.Cut

open Filter Set
open scoped Topology InnerProductSpace

variable {X : Type*} [TopologicalSpace X] {E : X → Type*}
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    {T : ∀ x, E x →L[ℝ] E x} {u v w z : ∀ x, E x} {f g : ℝ → ℝ}

private theorem continuous_polynomial
    (h : ∀ n : ℕ, Continuous (fun x => ⟪(T x ^ n) (u x),v x⟫_ℝ))
    (P : Polynomial ℝ) : Continuous (fun x => ⟪evaluate (T x) P (u x),v x⟫_ℝ) := by
  simp only [evaluate,sum_inner,real_inner_smul_left]
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (h i)

private theorem continuous_single (ht : ∀ x, Heat (T x))
    (h : ∀ n : ℕ, Continuous (fun x => ⟪(T x ^ n) (u x),v x⟫_ℝ))
    (hb : ∀ x : X, ∃ C > (0:ℝ), ∀ᶠ y in 𝓝 x, ‖u y‖ * ‖v y‖ ≤ C)
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) (hw : ∀ x, Acts (T x) f (u x) (w x)) :
    Continuous (fun x => ⟪w x,v x⟫_ℝ) := by
  refine continuous_iff_continuousAt.mpr fun x => Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨C,hC,hb'⟩ := hb x
  have he : 0 < ε / 4 / C := by positivity
  obtain ⟨P,hP⟩ := exists_polynomial_near_of_continuousOn (-1) 1 f hf _ he
  let G (y : X) := ⟪evaluate (T y) P (u y),v y⟫_ℝ
  let F (y : X) := ⟪w y,v y⟫_ℝ
  have hd (y) (hy : ‖u y‖ * ‖v y‖ ≤ C) : dist (G y) (F y) ≤ ε / 4 := by
    unfold F G
    rw [Real.dist_eq,← inner_sub_left]
    refine (abs_real_inner_le_norm _ _).trans ?_
    refine (mul_le_mul_of_nonneg_right
      ((hw y).approximate (ht y) he.le hP) (norm_nonneg _)).trans ?_
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hy he.le).trans_eq (div_mul_cancel₀ _ hC.ne')
  have hc : Continuous G := continuous_polynomial h P
  filter_upwards [hb',Metric.tendsto_nhds.mp (hc.tendsto x) (ε/4) (by positivity)]
    with y hy hy'
  change dist (F y) (F x) < ε
  have h₁ := dist_triangle (F y) (G y) (F x)
  rw [dist_comm (F y) (G y)] at h₁
  have hx := hb'.self_of_nhds
  linarith [hd x hx,hd y hy,dist_triangle (G y) (G x) (F x)]

omit [∀ x, InnerProductSpace ℝ (E x)] in
private theorem bounded {a : X → ℝ} (ha : Continuous a)
    (h : ∀ x, ‖u x‖ * ‖v x‖ ≤ a x) (x : X) :
    ∃ C > (0:ℝ), ∀ᶠ y in 𝓝 x, ‖u y‖ * ‖v y‖ ≤ C := by
  have hp := (show 0 ≤ ‖u x‖ * ‖v x‖ from by positivity).trans (h x)
  refine ⟨a x + 1,by positivity,?_⟩
  exact ((ha.tendsto x).eventually_lt_const (lt_add_one _)).mono fun y hy =>
    (h y).trans hy.le

/-- Continuous heat moments give continuous pairings for two
independently chosen continuous filters. -/
theorem continuous_pair (ht : ∀ x, Heat (T x))
    (hu : Continuous (fun x => ‖u x‖)) (hv : Continuous (fun x => ‖v x‖))
    (h : ∀ n : ℕ, Continuous (fun x => ⟪(T x ^ n) (u x),v x⟫_ℝ))
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) (hw : ∀ x, Acts (T x) f (u x) (w x))
    (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) (hz : ∀ x, Acts (T x) g (v x) (z x)) :
    Continuous (fun x => ⟪w x,z x⟫_ℝ) := by
  have hb := bounded (u := u) (v := v) (hu.mul hv) (fun _ => le_rfl)
  have hm (n : ℕ) : Continuous (fun x => ⟪(T x ^ n) (v x),w x⟫_ℝ) := by
    have hc := continuous_single ht h hb ((continuousOn_id.pow n).mul hf)
      (fun x => (hw x).power (ht x) n)
    exact hc.congr fun x => ((ht x).power_inner n (w x) (v x)).trans (real_inner_comm _ _)
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hp : 0 ≤ B := (norm_nonneg _).trans (hB (-1) ⟨le_rfl,by norm_num⟩)
  have hb' := bounded (u := v) (v := w) (hv.mul (continuous_const.mul hu)) (fun x =>
    mul_le_mul_of_nonneg_left ((hw x).norm_le (ht x) hp
      (fun t ht' => by simpa using hB t ht')) (norm_nonneg _))
  exact (continuous_single ht hm hb' hg hz).congr fun x => real_inner_comm _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Transport.Cut
end
end

/-! Spectral filtering preserves a closed invariant preparation
space. Its central eigenspace is recovered on a finite-dimensional
span as soon as the scalar filter equals one at the central point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Transport.Cut

open Module.End Set Submodule
open scoped InnerProductSpace

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T A : E →L[ℝ] E} {f : ℝ → ℝ} {V C : Submodule ℝ E}

theorem Acts.mem {u w : E} (hw : Acts T f u w) (h : Heat T)
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) (hc : IsClosed (C : Set E))
    (ht : ∀ v ∈ C, T v ∈ C) (hu : u ∈ C) : w ∈ C := by
  suffices hw' : w ∈ closure (C : Set E) by rw [hc.closure_eq] at hw'; exact hw'
  have hv (n : ℕ) : (T ^ n) u ∈ C := by
    induction n with
    | zero => simpa using hu
    | succ n ih => rw [pow_succ']; exact ht _ ih
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  have hd : 0 < ‖u‖ + 1 := by positivity
  have he : 0 < ε / (‖u‖ + 1) := by positivity
  obtain ⟨P,hP⟩ := exists_polynomial_near_of_continuousOn (-1) 1 f hf _ he
  refine ⟨evaluate T P u,C.sum_mem fun n _ => C.smul_mem _ (hv n),?_⟩
  rw [dist_comm,dist_eq_norm]
  exact (hw.approximate h he.le hP).trans_lt
    ((mul_lt_mul_of_pos_left (lt_add_one _) he).trans_eq (div_mul_cancel₀ _ hd.ne'))

theorem FilterMap.finite [FiniteDimensional ℝ V] (h : FilterMap T V f A) (u : I → E) :
    FiniteDimensional ℝ (span ℝ (range (fun i => A (u i))) : Submodule ℝ E) := by
  refine Submodule.finiteDimensional_of_le (S₂ := V) (span_le.mpr ?_)
  rintro _ ⟨i,rfl⟩
  exact h.mem (u i)

theorem FilterMap.kernel [FiniteDimensional ℝ V] (h : FilterMap T V f A)
    (hT : Heat T) (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) {r : ℝ} (hr : f r = 1)
    (ht : ∀ v ∈ C, T v ∈ C) {u : I → E} (hu : (span ℝ (range u)).topologicalClosure = C) :
    span ℝ (range (fun i => A (u i))) ⊓ LinearMap.ker (T.toLinearMap - r • LinearMap.id) =
      C ⊓ eigenspace T.toLinearMap r := by
  let W := span ℝ (range (fun i => A (u i)))
  have : FiniteDimensional ℝ W := h.finite u
  have hc : IsClosed (C : Set E) := hu ▸ (span ℝ (range u)).isClosed_topologicalClosure
  have hw : W ≤ C := by
    refine span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    refine (h.acts _).mem hT hf hc ht ?_
    rw [← hu]
    exact le_topologicalClosure _ (subset_span (mem_range_self i))
  have ha : C ≤ W.comap A.toLinearMap := by
    rw [← hu]
    refine topologicalClosure_minimal _ (span_le.mpr ?_) ?_
    · rintro _ ⟨i,rfl⟩
      exact subset_span (mem_range_self i)
    exact W.isClosed_of_finiteDimensional.preimage A.continuous
  have he : LinearMap.ker (T.toLinearMap - r • LinearMap.id) = eigenspace T.toLinearMap r :=
    eigenspace_def.symm
  rw [he]
  refine le_antisymm (inf_le_inf_right _ hw) ?_
  intro x hx
  have hx' : A x ∈ W := ha hx.1
  rw [h.eigen r x hx.2,hr,one_smul] at hx'
  exact ⟨hx',hx.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Transport.Cut
end
end
