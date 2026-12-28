module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Sparse.Table

/-! A one-sided comparison of products of two unscaled tables.
The two selected rows can depend on both configurations and the
tolerance. The orientation is reversed by swapping configurations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Sparse

open Critical Critical.Interaction Filter QFTInfra.Foundation QFTInfra.WightmanAxiom
open Equator.Rigid.Reflect (channel)
open Equator.Rigid.Sparse (Agree)
open Stress.Fusion.Charge (signs)
open FirstZero.Ball (Analytic)
open scoped Topology

variable {m : ℕ} {A B : ℕ → Kernel 2} {K L : Kernel 2}
    {P Q : FieldLaw 2} {M N : MomentFamily 2} {U V : JointDistribution 2 (Fin 2)}
    {f g : Config 2 (m+m) → ℕ → ℝ} {W : Set (Config 2 (m+m))}
    {r s : ℕ → ℝ} {x y : Config 2 (m+m)}

def Relative (W : Set (Config 2 (m+m))) (f g : Config 2 (m+m) → ℕ → ℝ) : Prop :=
  ∀ x ∈ W, ∀ y ∈ W, ∀ ε > (0:ℝ),
    ∃ᶠ k : ℕ × ℕ in atTop ×ˢ atTop,
      f x k.1 * g y k.2 ≤ (1 + ε) * (f y k.1 * g x k.2)

def Observes (A : ℕ → Kernel 2) (r : ℕ → ℝ) (f : Config 2 (m+m) → ℕ → ℝ) : Prop :=
  (∀ i, 0 < r i) ∧ ∀ i x, channel (A i) (signs m m) x = r i * f x i

theorem Relative.le (h : Relative W f g) (ha : Tracks A K) (hb : Tracks B L)
    (hf : Observes A r f) (hg : Observes B s g) (hw : Patch W) (hx : x ∈ W) (hy : y ∈ W) :
    channel K (signs m m) x * channel L (signs m m) y ≤
      channel K (signs m m) y * channel L (signs m m) x := by
  have he : Tendsto (fun ε : ℝ => 1 + ε) (𝓝[>] 0) (𝓝 1) := by
    have h₀ : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [add_zero] using h₀.const_add 1
  have he' := he.mul_const (channel K (signs m m) y * channel L (signs m m) x)
  rw [one_mul] at he'
  refine le_of_tendsto_of_tendsto tendsto_const_nhds he' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hx₁ := (ha.limit (signs m m) (hw.1 x hx)).comp
    (tendsto_fst : Tendsto Prod.fst (atTop ×ˢ (atTop : Filter ℕ)) atTop)
  have hy₁ := (ha.limit (signs m m) (hw.1 y hy)).comp
    (tendsto_fst : Tendsto Prod.fst (atTop ×ˢ (atTop : Filter ℕ)) atTop)
  have hx₂ := (hb.limit (signs m m) (hw.1 x hx)).comp
    (tendsto_snd : Tendsto Prod.snd ((atTop : Filter ℕ) ×ˢ atTop) atTop)
  have hy₂ := (hb.limit (signs m m) (hw.1 y hy)).comp
    (tendsto_snd : Tendsto Prod.snd ((atTop : Filter ℕ) ×ˢ atTop) atTop)
  refine le_of_tendsto_of_tendsto_of_frequently (hx₁.mul hy₂)
    ((hy₁.mul hx₂).const_mul (1 + ε)) ?_
  refine (h x hx y hy ε hε).mono fun k hk => ?_
  simp only [Function.comp_apply,hf.2,hg.2]
  convert mul_le_mul_of_nonneg_left hk (mul_pos (hf.1 k.1) (hg.1 k.2)).le using 1 <;> ring

variable (ha : Tracks A K) (hb : Tracks B L)
    (hr : Reconstructs P M U) (hk : RepresentsSeparated M K) (hk' : Analytic K)
    (ht : Reconstructs Q N V) (hl : RepresentsSeparated N L) (hl' : Analytic L)
    {v : Config 2 2} {a : Fin 2 → Fin 2} (hi : Function.Injective v)
    (he : K 2 a v = L 2 a v) (hu : L 2 a v ≠ 0)

include hb ht hl hl' hi hu

theorem Patch.nonzero (hw : Patch W) (hm : 1 ≤ m) :
    ∃ y ∈ W, channel L (signs m m) y ≠ 0 := by
  by_contra! hz
  have hd : Read L L m 0 := ⟨W,hw,fun y hy => by rw [hz y hy,mul_zero]⟩
  exact zero_ne_one ((hd.multiple hl' hl' hb hb).one ht hl ht hl hi rfl hu hm)

include ha hr hk hk' he

theorem Relative.agree (h : Relative W f g) (hf : Observes A r f) (hg : Observes B s g)
    (hw : Patch W) (hm : 1 ≤ m) : Agree K L (m+m) := by
  obtain ⟨y,hy,hne⟩ := hw.nonzero hb ht hl hl' hi hu hm
  have hd : Read K L m (channel K (signs m m) y / channel L (signs m m) y) := by
    refine ⟨W,hw,fun x hx => ?_⟩
    have he' := (h.le ha hb hf hg hw hx hy).antisymm (h.le ha hb hf hg hw hy hx)
    rw [div_mul_eq_mul_div,eq_div_iff hne]
    exact he'
  exact (hd.multiple hk' hl' ha hb).agree hr hk ht hl hi he hu hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Sparse
end
