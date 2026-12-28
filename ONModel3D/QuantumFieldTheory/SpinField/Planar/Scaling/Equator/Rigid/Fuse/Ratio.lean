module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Fuse.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reflect.Balance

/-! Any diverging dipole recovers the word of all the other slots.
Its moving endpoint can approach along an arbitrary curve. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Fuse

open Critical Critical.Interaction Filter QFTInfra.Foundation Reflect
open FirstZero.Ball (Analytic)
open scoped Topology

variable {ι : Type} {L : Filter ι} {n : ℕ} {K : Kernel 2} {x : Config 2 n}
    {a : Point 2} {b : ι → Point 2}

theorem fixed_limit (hk : Analytic K) (hb : Tendsto b L (𝓝 a)) {p : Point 2} (hp : a ≠ p) :
    Tendsto (fun j => pair K (b j) p) L (𝓝 (pair K a p)) := by
  have hi : Function.Injective (![a,p] : Config 2 2) := Matrix.injective_pair_iff_ne.mpr hp
  have hd : Tendsto (fun j => (![b j,p] : Config 2 2)) L (𝓝 ![a,p]) := by
    refine tendsto_pi_nhds.mpr ?_
    intro i
    fin_cases i
    · exact hb
    · exact tendsto_const_nhds
  exact ((hk 2 ![0,0] _ hi).continuousAt.tendsto.comp hd).const_mul 2

theorem Bounded.ratio (hf : Bounded K) (hk : Analytic K) (s : Fin n → Bool)
    (hi : Function.Injective x) (ha : ∀ i, a ≠ x i)
    (hb : Tendsto b L (𝓝 a)) (hne : ∀ᶠ j in L, a ≠ b j)
    (hd : Tendsto (fun j => pair K a (b j)) L atTop) :
    Tendsto (fun j => channel K (extend s) (prepend a (b j) x) / pair K a (b j)) L
      (𝓝 (channel K s x)) := by
  obtain ⟨u, hu⟩ := (Set.finite_range (fun i => pair K a (x i))).bddAbove
  obtain ⟨v, hv⟩ := (Set.finite_range
    (fun p : Fin n × Fin n => pair K (x p.1) (x p.2))).bddAbove
  let C := max 0 (max u v) + 1
  have hc : 0 < C := (le_max_left _ _).trans_lt (lt_add_one _)
  have hu' (i) : pair K a (x i) < C :=
    (hu (Set.mem_range_self i)).trans_lt
      (((le_max_left u v).trans (le_max_right _ _)).trans_lt (lt_add_one _))
  have hv' (i k) : pair K (x i) (x k) < C :=
    (hv (Set.mem_range_self (i,k))).trans_lt
      (((le_max_right u v).trans (le_max_right _ _)).trans_lt (lt_add_one _))
  have hm : ∀ᶠ j in L, ∀ i, b j ≠ x i :=
    eventually_all.mpr fun i => hb.eventually (eventually_ne_nhds (ha i))
  have hn : ∀ᶠ j in L, ∀ i, pair K (b j) (x i) < C :=
    eventually_all.mpr fun i => (fixed_limit hk hb (ha i)).eventually_lt_const (hu' i)
  have ht := (tendsto_inv_atTop_zero.comp hd).const_mul (cost C (plus s).length (minus s).length)
  rw [mul_zero] at ht
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ => dist_nonneg) ?_ ht)
  filter_upwards [hm, hn, hne, hd.eventually_gt_atTop 0] with j hj hk' hne' hp
  have hh := hf s hc hi hne' ha hj hu' hk' (fun i k _ => hv' i k)
  have hr := div_le_div_of_nonneg_right hh hp.le
  rw [← abs_of_pos hp, ← abs_div] at hr
  simp only [sub_div, mul_div_cancel_left₀ _ hp.ne', abs_of_pos hp] at hr
  simpa only [Real.dist_eq,
    div_eq_mul_inv, Function.comp_apply] using hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Fuse
