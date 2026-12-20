module

public import ONModel3D.StatisticalMechanics.LeeYang.Normalize
public import ONModel3D.StatisticalMechanics.LeeYang.Open
public import ONModel3D.StatisticalMechanics.LeeYang.Closed
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Strict hyperbolicity is open for continuous families of fixed degree.
The ordinary condition is closed away from vanishing leading coefficients,
continuity/cone-heat.md, lines 28–37. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open Filter
open scoped Topology

open MvPolynomial

variable {ι : Type*} {d : ℕ} {P Q : MvPolynomial ι ℝ} {e x v : ι → ℝ}

theorem nonzero_direction (hd : 0 < d) (hP : P.IsHomogeneous d)
    (he : eval e P ≠ 0) : ∃ i, e i ≠ 0 := by
  by_contra! h
  have hz : (0:ℝ) • e = e := funext fun i => by simp [h i]
  have hu := hP.eval_smul 0 e
  rw [hz,zero_pow hd.ne',zero_mul] at hu
  exact he hu

theorem hyperbolic_of_limit {A : Type*} {l : Filter A} [NeBot l]
    {F : A → MvPolynomial ι ℝ} {v : A → ι → ℝ}
    (he : eval e P ≠ 0) (hh : ∀ᶠ a in l, (F a).IsHomogeneous d)
    (hp : ∀ᶠ a in l, (F a).HyperbolicAt (v a))
    (ht : ∀ x, ∀ t : ℝ, Tendsto (fun a => eval (x + t • v a) (F a)) l
      (𝓝 (eval (x + t • e) P))) : P.HyperbolicAt e := by
  refine ⟨he,fun x => ?_⟩
  apply splits_of_tendsto (d := d) (P := fun a => affineLineRestriction x (v a) (F a))
    (hh.mono fun a h => h.natDegree_affineLineRestriction_le _ _) (hp.mono fun _ h => h.2 x)
  intro t
  simp only [line_eval]
  exact ht x t

theorem hyperbolic_of_frequently {A : Type*} [TopologicalSpace A]
    {F : A → MvPolynomial ι ℝ} {v : A → ι → ℝ} {a : A}
    (hh : ∀ b, (F b).IsHomogeneous d)
    (hc : Continuous (fun p : A × (ι → ℝ) => eval p.2 (F p.1))) (hv : Continuous v)
    (he : eval (v a) (F a) ≠ 0) (hp : ∃ᶠ b in 𝓝 a, (F b).HyperbolicAt (v b)) :
    (F a).HyperbolicAt (v a) := by
  let S := {b | (F b).HyperbolicAt (v b)}
  have hne : NeBot (𝓝[S] a) := frequently_iff_neBot.mp hp
  refine hyperbolic_of_limit (l := 𝓝[S] a) (F := F) (v := v) he
    (Eventually.of_forall hh) self_mem_nhdsWithin ?_
  intro x t
  have hu : Continuous (fun b : A => (b, x + t • v b)) :=
    continuous_id.prodMk ((continuous_const (y := x)).add (hv.const_smul t))
  have ht := (hc.comp hu).tendsto a
  exact ht.mono_left nhdsWithin_le_nhds

theorem eventually_strict [Fintype ι] {A : Type*} [TopologicalSpace A]
    {F : A → MvPolynomial ι ℝ} {v : A → ι → ℝ} {a : A}
    (hd : 0 < d) (hh : ∀ b, (F b).IsHomogeneous d)
    (hc : Continuous (fun p : A × (ι → ℝ) => eval p.2 (F p.1))) (hv : Continuous v)
    (hs : Strict (F a) (v a)) : ∀ᶠ b in 𝓝 a, Strict (F b) (v b) := by
  obtain ⟨i,hi⟩ := nonzero_direction hd (hh a) hs.1.1
  let S := Metric.sphere (0 : ι → ℝ) 1 ∩ {x | x i = 0}
  have hk : IsCompact S :=
    (isCompact_sphere _ _).inter_right (isClosed_eq (continuous_apply i) continuous_const)
  have hU : ∀ᶠ b in 𝓝 a, ∀ x ∈ S, (affineLineRestriction x (v b) (F b)).Splits ∧
      (affineLineRestriction x (v b) (F b)).roots.Nodup := by
    refine hk.eventually_forall_of_forall_eventually (fun x hx => ?_)
    have hn : ∀ r : ℝ, x ≠ r • v a := by
      intro r he
      have he₀ : r * v a i = 0 := by
        change (r • v a) i = 0
        rw [← he]
        exact hx.2
      have hr := (mul_eq_zero.mp he₀).resolve_right hi
      have hu := hx.1
      simp [he,hr] at hu
    let G (p : A × (ι → ℝ)) := affineLineRestriction p.2 (v p.1) (F p.1)
    have ht (t : ℝ) : Tendsto (fun p => (G p).eval t) (𝓝 (a,x)) (𝓝 ((G (a,x)).eval t)) := by
      simp only [G,line_eval]
      have hf : Continuous (fun p : A × (ι → ℝ) => (p.1,p.2 + t • v p.1)) :=
        continuous_fst.prodMk (continuous_snd.add ((hv.comp continuous_fst).const_smul t))
      exact (hc.comp hf).tendsto (a,x)
    have hu := eventually_simple (P := G) (l := 𝓝 (a,x))
      ((hh a).natDegree_affineLineRestriction_eq x (v a) hs.1.1)
      (hs.1.2 x) (hs.2 x hn) (Eventually.of_forall fun p : A × (ι → ℝ) =>
        (hh p.1).natDegree_affineLineRestriction_le p.2 (v p.1)) ht
    exact hu.mono fun _ h => h.2
  have hn : ∀ᶠ b in 𝓝 a, eval (v b) (F b) ≠ 0 :=
    ((hc.comp (continuous_id.prodMk hv)).tendsto a).eventually (eventually_ne_nhds hs.1.1)
  have hi' := (((continuous_apply i).comp hv).tendsto a).eventually (eventually_ne_nhds hi)
  filter_upwards [hU,hn,hi'] with b hb hh₀ hb₀
  exact strict_of_unit (hh b) hh₀ hb₀ fun x hx hy =>
    hb x ⟨by simpa only [Metric.mem_sphere,dist_zero_right] using hy,hx⟩

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
end
