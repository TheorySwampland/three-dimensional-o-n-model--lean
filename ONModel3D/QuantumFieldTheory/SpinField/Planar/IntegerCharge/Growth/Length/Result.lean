module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Length.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Return.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Length.Prefix
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Length.Expense
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Length.Rare
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Length.Select

/-! If the two-charge power bound fails, one fixed family of magnetic
records has positive upper density and a uniform fourth deficit. On
this family the slope of the saved cost tends to zero, even if the
inner comparison scale is chosen after the endpoint. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Length

open History Filter NonGaussian NonGaussian.Long.Profile

structure Rich (ν : State) (η : ℝ) (E : Set ℕ) : Prop where
  positive : 0 < η
  small : η < 1/8
  dense : Return.Dense E
  selected : ∀ v ∈ E, Selected ν η v
  slow : ∀ v ∈ E, Slow (saved ν (3-η/2)) (η/2) v
  flat : ∀ τ : ℝ, 0 < τ → ∀ᶠ v : ℕ in atTop, v ∈ E → Slow (saved ν (3-η/2)) τ v
  deficit : ∃ (j k : ℕ) (ε : ℝ), 0 < k ∧ 0 < ε ∧ ∀ v ∈ E, ε ≤ deficitAt ν k (v+j)

variable {ν : State} {a : ℕ → ℕ} {E B : Set ℕ}

private theorem dense_diff (ha : Tendsto a atTop atTop) {γ : ℝ} (hγ : 0 < γ)
    (hc : ∀ n, γ * a n < (count E 0 (a n+1) : ℝ)) (hb : Rare a B) :
    Return.Dense (E \ B) := by
  refine ⟨γ/4, by positivity, frequently_atTop.mpr fun N => ?_⟩
  obtain ⟨n,hn,h₁,hb⟩ := ((ha.eventually (eventually_ge_atTop N)).and
    ((ha.eventually (eventually_ge_atTop 1)).and (hb _ (half_pos hγ)))).exists
  refine ⟨a n + 1, by omega, ?_⟩
  have hi : E ⊆ E \ B ∪ B := fun i hi => by
    by_cases he : i ∈ B
    · exact .inr he
    exact .inl ⟨hi,he⟩
  have hm := Nat.cast_le (α := ℝ) |>.mpr
    ((count_mono hi 0 (a n+1)).trans (count_union _ _ _ _))
  have hh : (1:ℝ) ≤ a n := by exact_mod_cast h₁
  rw [Nat.cast_add] at hm
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [hm,hb,hc n,mul_le_mul_of_nonneg_left hh hγ.le]

private theorem many (h : ¬ Rare a E) :
    ∃ (b : ℕ → ℕ) (γ : ℝ), StrictMono b ∧ 0 < γ ∧
      ∀ n, γ * a (b n) < (count E 0 (a (b n)+1) : ℝ) := by
  unfold Rare at h
  obtain ⟨γ,hγ⟩ := not_forall.mp h
  obtain ⟨hp,hf⟩ := not_imp.mp hγ
  obtain ⟨b,hb,hc⟩ := extraction_of_frequently_atTop (not_eventually.mp hf)
  exact ⟨b,γ,hb,hp,fun n => lt_of_not_ge (hc n)⟩

private theorem restrict (ha : Prefix ν a) {η : ℝ} (hη : 0 < η) (hη' : η < 1/8)
    (h : ¬ Rare a E) :
    ∃ S ⊆ E, Return.Dense S ∧ (∀ v ∈ S, Slow (saved ν (3-η/2)) (η/2) v) ∧
      ∀ τ : ℝ, 0 < τ → ∀ᶠ v in atTop, v ∈ S → Slow (saved ν (3-η/2)) τ v := by
  obtain ⟨b,γ,hb,hγ,hc⟩ := many h
  have ht := ha.comp hb
  let f := saved ν (3-η/2)
  let B (m : ℕ) := {v | ¬ Slow f (1 / ((m:ℝ)+1)) v}
  have hm : Monotone B := by
    intro m n h v hv hs
    refine hv fun i hi => (hs i hi).trans (mul_le_mul_of_nonneg_right ?_
      (sub_nonneg.mpr (Nat.cast_le.mpr hi)))
    exact one_div_le_one_div_of_le (by positivity) (add_le_add_left (Nat.cast_le.mpr h) _)
  have hs := fun τ => ht.slow (3-η/2) τ (by linarith only [hη']) (by linarith only [hη])
  obtain ⟨c,hm',hr⟩ := diagonal ht.grows hm (fun m => hs _ (by positivity))
  let bad := {v | ∃ m, a (b (c m)) < v ∧ v ∈ B m} ∪ {v | ¬ Slow f (η/2) v}
  have hr' : Rare (a ∘ b ∘ c) bad := hr.union ((hs _ (half_pos hη)).comp hm')
  refine ⟨E \ bad,Set.sdiff_subset,dense_diff (ht.comp hm').grows hγ (fun n => hc (c n)) hr',
    fun v hv => Classical.byContradiction fun hn => hv.2 (.inr hn),fun τ hτ => ?_⟩
  obtain ⟨m,hm⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const hτ).exists
  filter_upwards [eventually_gt_atTop (a (b (c m)))] with v hv he
  have hslow : Slow f (1 / ((m:ℝ)+1)) v := by
    by_contra hh
    exact he.2 (.inl ⟨m,hv,hh⟩)
  exact fun i hi => (hslow i hi).trans
    (mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr (Nat.cast_le.mpr hi)))

theorem rich (hν : IsFreeBoundaryState betaChi ν) (h : ¬ PowerBound ν) :
    ∃ η E, Rich ν η E := by
  obtain ⟨a,ha⟩ := «prefix» hν h
  have hp := not_poor hν ha
  unfold Poor at hp
  simp only [not_forall] at hp
  obtain ⟨η,hη,hη',j,k,hk,ε,he,hr⟩ := hp
  obtain ⟨S,hs,hd,hslow,hflat⟩ := restrict ha hη hη' hr
  exact ⟨η,S,hη,hη',hd,fun _ hv => (hs hv).1,hslow,hflat,
    j,k,ε,hk,he,fun _ hv => (hs hv).2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Length
