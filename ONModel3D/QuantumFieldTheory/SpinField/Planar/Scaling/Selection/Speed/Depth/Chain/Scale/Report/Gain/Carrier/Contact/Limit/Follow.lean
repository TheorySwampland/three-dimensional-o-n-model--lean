module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Equivariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Layer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Vectors of a sequence of letter laws and their limit. Both are
approximated by functions of the same finite word, and these functions
converge word by word. The relation is kept by sums, multiples, shifts
and uniform limits, and all inner products converge. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact

open Filter Finset MeasureTheory Reference
open Meet.Reading (Hilbert event measurable_event mark overlap project)
open Meet.Restart (Layer.translate Layer.translate_expand)
open StatisticalMechanics (move moveIndex)
open scoped Classical RealInnerProductSpace Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ι : Type*} {l : Filter ι} {p : ι → Letters A} {q : Letters A}

/-- Every finite word has the limiting probability. -/
@[expose] def Words (l : Filter ι) (p : ι → Letters A) (q : Letters A) : Prop :=
  ∀ (S : Finset Site) (x : ↥S → A), Tendsto (fun i => entries (p i) S x) l (𝓝 (entries q S x))

@[expose] def Follows (l : Filter ι) (p : ι → Letters A) (q : Letters A) (V : ∀ i, Hilbert (p i))
    (W : Hilbert q) : Prop :=
  ∀ ε > (0:ℝ), ∃ (S : Finset Site) (F : ι → (↥S → A) → ℝ) (G : (↥S → A) → ℝ),
    (∀ x, Tendsto (fun i => F i x) l (𝓝 (G x))) ∧
    (∀ᶠ i in l, ‖V i - (Hilbert.tests (p i)).expand S (F i)‖ ≤ ε) ∧
    ‖W - (Hilbert.tests q).expand S G‖ ≤ ε

theorem expand_add (p : Letters A) (S : Finset Site) (a b : (↥S → A) → ℝ) :
    (Hilbert.tests p).expand S a + (Hilbert.tests p).expand S b =
      (Hilbert.tests p).expand S fun x => a x + b x := by
  simp only [Meet.Reading.Tests.expand,add_smul,sum_add_distrib]

theorem expand_smul (p : Letters A) (S : Finset Site) (c : ℝ) (a : (↥S → A) → ℝ) :
    c • (Hilbert.tests p).expand S a = (Hilbert.tests p).expand S fun x => c * a x := by
  simp only [Meet.Reading.Tests.expand,smul_sum,smul_smul]

theorem expand_pair (p : Letters A) (S : Finset Site) (a b : (↥S → A) → ℝ) :
    ⟪(Hilbert.tests p).expand S a,(Hilbert.tests p).expand S b⟫ =
      ∑ x, entries p S x * (a x * b x) := by
  rw [Meet.Reading.Tests.expand,Meet.Reading.Tests.expand,sum_inner]
  refine sum_congr rfl fun x _ => ?_
  rw [inner_sum]
  simp only [real_inner_smul_left,real_inner_smul_right]
  have h (y : ↥S → A) : ⟪(Hilbert.tests p).word S x,(Hilbert.tests p).word S y⟫ =
      if y = x then entries p S x else 0 := by
    refine (overlap p (measurable_event S x) (measurable_event S y)).trans ?_
    split_ifs with hy
    · rw [hy,Set.inter_self]
      rfl
    · rw [Set.disjoint_iff_inter_eq_empty.mp,measureReal_empty]
      exact Set.disjoint_left.mpr fun w h₁ h₂ => hy (h₂.symm.trans h₁)
  simp only [h,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]
  ring

/-- Local functions with converging values. -/
theorem follows_expand {S : Finset Site} {F : ι → (↥S → A) → ℝ} {G : (↥S → A) → ℝ}
    (h : ∀ x, Tendsto (fun i => F i x) l (𝓝 (G x))) :
    Follows l p q (fun i => (Hilbert.tests (p i)).expand S (F i)) ((Hilbert.tests q).expand S G) :=
  fun ε hε => ⟨S,F,G,h,.of_forall fun i => by rw [sub_self,norm_zero]; exact hε.le,by
    rw [sub_self,norm_zero]
    exact hε.le⟩

theorem follows_word (S : Finset Site) (x : ↥S → A) :
    Follows l p q (fun i => (Hilbert.tests (p i)).word S x) ((Hilbert.tests q).word S x) := by
  have he (p : Letters A) : (Hilbert.tests p).expand S (fun y => if x = y then 1 else 0) =
      (Hilbert.tests p).word S x := by
    simp [Meet.Reading.Tests.expand,ite_smul]
  have h := follows_expand (l := l) (p := p) (q := q) (S := S)
    (F := fun _ y => if x = y then 1 else 0) fun y => tendsto_const_nhds
  simpa only [he] using h

namespace Follows

variable {V V' : ∀ i, Hilbert (p i)} {W W' : Hilbert q}

theorem mono {l' : Filter ι} (h : Follows l p q V W) (hl : l' ≤ l) : Follows l' p q V W :=
  fun ε hε => by
    obtain ⟨S,F,G,h₁,h₂,h₃⟩ := h ε hε
    exact ⟨S,F,G,fun x => (h₁ x).mono_left hl,h₂.filter_mono hl,h₃⟩

theorem congr (h : Follows l p q V W) (he : ∀ᶠ i in l, V i = V' i) : Follows l p q V' W :=
  fun ε hε => by
    obtain ⟨S,F,G,h₁,h₂,h₃⟩ := h ε hε
    refine ⟨S,F,G,h₁,?_,h₃⟩
    filter_upwards [h₂,he] with i hi hv
    rwa [← hv]

theorem add (h : Follows l p q V W) (h' : Follows l p q V' W') :
    Follows l p q (fun i => V i + V' i) (W + W') := by
  intro ε hε
  obtain ⟨S,F,G,h₁,h₂,h₃⟩ := h (ε/2) (half_pos hε)
  obtain ⟨S',F',G',k₁,k₂,k₃⟩ := h' (ε/2) (half_pos hε)
  let T := S ∪ S'
  have hS : S ⊆ T := subset_union_left
  have hS' : S' ⊆ T := subset_union_right
  have hh {r : Letters A} (x y : Hilbert r) (a : (↥S → A) → ℝ) (b : (↥S' → A) → ℝ)
      (hx : ‖x - (Hilbert.tests r).expand S a‖ ≤ ε/2) (hy : ‖y - (Hilbert.tests r).expand S' b‖ ≤ ε/2) :
      ‖x + y - (Hilbert.tests r).expand T fun w => a (project hS w) + b (project hS' w)‖ ≤ ε := by
    have he : (Hilbert.tests r).expand T (fun w => a (project hS w) + b (project hS' w)) =
        (Hilbert.tests r).expand S a + (Hilbert.tests r).expand S' b := by
      rw [(Hilbert.tests r).expand_refine hS,(Hilbert.tests r).expand_refine hS',expand_add]
      rfl
    rw [he,add_sub_add_comm]
    exact (norm_add_le _ _).trans ((add_le_add hx hy).trans_eq (add_halves ε))
  refine ⟨T,fun i w => F i (project hS w) + F' i (project hS' w),
    fun w => G (project hS w) + G' (project hS' w),fun w => (h₁ _).add (k₁ _),?_,hh _ _ _ _ h₃ k₃⟩
  filter_upwards [h₂,k₂] with i hi ki
  exact hh _ _ _ _ hi ki

theorem smul {c : ι → ℝ} {d : ℝ} (hc : Tendsto c l (𝓝 d)) (h : Follows l p q V W) :
    Follows l p q (fun i => c i • V i) (d • W) := by
  intro ε hε
  have hd : 0 < |d|+1 := by positivity
  obtain ⟨S,F,G,h₁,h₂,h₃⟩ := h (ε/(|d|+1)) (div_pos hε hd)
  have hh {r : Letters A} (x : Hilbert r) (a : (↥S → A) → ℝ) {b : ℝ} (hb : |b| ≤ |d|+1)
      (hx : ‖x - (Hilbert.tests r).expand S a‖ ≤ ε/(|d|+1)) :
      ‖b • x - (Hilbert.tests r).expand S fun w => b * a w‖ ≤ ε := by
    rw [← expand_smul,← smul_sub,norm_smul,Real.norm_eq_abs]
    refine (mul_le_mul hb hx (norm_nonneg _) hd.le).trans_eq ?_
    exact mul_div_cancel₀ _ hd.ne'
  refine ⟨S,fun i w => c i * F i w,fun w => d * G w,fun w => hc.mul (h₁ w),?_,
    hh _ _ (by linarith only) h₃⟩
  filter_upwards [h₂,hc.abs.eventually_lt_const (lt_add_one |d|)] with i hi ci
  exact hh _ _ ci.le hi

theorem const_smul (c : ℝ) (h : Follows l p q V W) : Follows l p q (fun i => c • V i) (c • W) :=
  h.smul tendsto_const_nhds

theorem sub (h : Follows l p q V W) (h' : Follows l p q V' W') :
    Follows l p q (fun i => V i - V' i) (W - W') := by
  have hh := h.add (h'.const_smul (-1))
  simpa only [neg_one_smul,← sub_eq_add_neg] using hh

theorem zero : Follows l p q (fun _ => 0) 0 := by
  have h := follows_expand (l := l) (p := p) (q := q) (S := ∅) (F := fun _ _ => 0) (G := fun _ => 0)
    fun _ => tendsto_const_nhds
  have he (p : Letters A) : (Hilbert.tests p).expand ∅ (fun _ => 0) = 0 := by
    simp [Meet.Reading.Tests.expand]
  simpa only [he] using h

theorem sum {J : Type*} (s : Finset J) {V : J → ∀ i, Hilbert (p i)} {W : J → Hilbert q}
    (h : ∀ j ∈ s, Follows l p q (V j) (W j)) :
    Follows l p q (fun i => ∑ j ∈ s, V j i) (∑ j ∈ s, W j) := by
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using zero
  | insert j s hj ih =>
    simp only [sum_insert hj]
    exact (h j (mem_insert_self j s)).add (ih fun k hk => h k (mem_insert_of_mem hk))

/-- Uniform approximation. -/
theorem of_close (h : ∀ ε > (0:ℝ), ∃ (V' : ∀ i, Hilbert (p i)) (W' : Hilbert q),
    Follows l p q V' W' ∧ (∀ᶠ i in l, ‖V i - V' i‖ ≤ ε) ∧ ‖W - W'‖ ≤ ε) : Follows l p q V W := by
  intro ε hε
  obtain ⟨V',W',h₁,h₂,h₃⟩ := h (ε/2) (half_pos hε)
  obtain ⟨S,F,G,k₁,k₂,k₃⟩ := h₁ (ε/2) (half_pos hε)
  refine ⟨S,F,G,k₁,?_,?_⟩
  · filter_upwards [h₂,k₂] with i hi ki
    rw [← sub_add_sub_cancel (V i) (V' i)]
    exact (norm_add_le _ _).trans ((add_le_add hi ki).trans_eq (add_halves ε))
  · rw [← sub_add_sub_cancel W W']
    exact (norm_add_le _ _).trans ((add_le_add h₃ k₃).trans_eq (add_halves ε))

theorem translate (hh : ∀ i, Homogeneous (p i)) (hq : Homogeneous q) (u : Site)
    (h : Follows l p q V W) :
    Follows l p q (fun i => Layer.translate (hh i) u (V i)) (Layer.translate hq u W) := by
  have hn {r : Letters A} (hr : Homogeneous r) (x : Hilbert r) : ‖Layer.translate hr u x‖ = ‖x‖ :=
    (Lp.compMeasurePreservingₗᵢ ℝ (Reference.shift u) _).norm_map x
  intro ε hε
  obtain ⟨S,F,G,h₁,h₂,h₃⟩ := h ε hε
  refine ⟨move u S,fun i w => F i (w ∘ moveIndex u S),fun w => G (w ∘ moveIndex u S),
    fun w => h₁ _,?_,?_⟩
  · filter_upwards [h₂] with i hi
    rwa [← Layer.translate_expand (hh i),← map_sub,hn]
  · rwa [← Layer.translate_expand hq,← map_sub,hn]

theorem norm (hp : Words l p q) (h : Follows l p q V W) : Tendsto (fun i => ‖V i‖) l (𝓝 ‖W‖) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨S,F,G,h₁,h₂,h₃⟩ := h (ε/4) (by positivity)
  have ht : Tendsto (fun i => ‖(Hilbert.tests (p i)).expand S (F i)‖) l
      (𝓝 ‖(Hilbert.tests q).expand S G‖) := by
    have hs (r : Letters A) (a : (↥S → A) → ℝ) : ‖(Hilbert.tests r).expand S a‖ =
        Real.sqrt (∑ x, entries r S x * (a x * a x)) := by
      rw [← expand_pair,real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]
    simp only [hs]
    exact (Real.continuous_sqrt.tendsto _).comp (tendsto_finsetSum _ fun x _ =>
      (hp S x).mul ((h₁ x).mul (h₁ x)))
  filter_upwards [h₂,(Metric.tendsto_nhds.mp ht) (ε/4) (by positivity)] with i hi hj
  rw [Real.dist_eq] at hj ⊢
  have k₁ := (abs_norm_sub_norm_le (V i) ((Hilbert.tests (p i)).expand S (F i))).trans hi
  have k₂ := (abs_norm_sub_norm_le W ((Hilbert.tests q).expand S G)).trans h₃
  rw [abs_le] at k₁ k₂
  rw [abs_lt] at hj ⊢
  constructor <;> linarith only [k₁.1,k₁.2,k₂.1,k₂.2,hj.1,hj.2]

theorem inner (hp : Words l p q) (h : Follows l p q V W) (h' : Follows l p q V' W') :
    Tendsto (fun i => ⟪V i,V' i⟫) l (𝓝 ⟪W,W'⟫) := by
  simp only [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two]
  have h₀ := (h.add h').norm hp
  have h₁ := h.norm hp
  have h₂ := h'.norm hp
  exact (((h₀.mul h₀).sub (h₁.mul h₁)).sub (h₂.mul h₂)).div_const 2

/-- Vectors which tend to zero have the limit zero. -/
theorem eq_zero [l.NeBot] (hp : Words l p q) (h : Follows l p q V W)
    (hv : Tendsto (fun i => ‖V i‖) l (𝓝 0)) : W = 0 :=
  norm_eq_zero.mp (tendsto_nhds_unique (h.norm hp) hv)

theorem eq [l.NeBot] (hp : Words l p q) (h : Follows l p q V W) (h' : Follows l p q V W') : W = W' := by
  refine sub_eq_zero.mp ((h.sub h').eq_zero hp ?_)
  simp only [sub_self,norm_zero]
  exact tendsto_const_nhds

end Follows

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact
end
