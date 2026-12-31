module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Dual.Prepared
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Reference.Approx
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Relative.Lower
import UniqueCFT.Entropy.Pressure.Approximation.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

/-! Both vectors in the relative entropy may vary. Continuity of
the reciprocal trial uses convergence of the reference in the
one-dimensional amplification. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Reference

open Filter MeasureTheory Real Set
open UniqueCFT.Entropy.PulseWord.Algebra (expect)
open UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain (relative)
open UniqueCFT.Entropy.Kosaki (integrand)
open UniqueCFT.Entropy.Pressure.Approximation
open Refined.Dual (prepared_bound majorant integrable_majorant)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω η x : H} {C t : ℝ} {y z : ℕ → H}

def price (M : VonNeumannAlgebra H) (Ω x : H) := relative M (expect x) (expect Ω)

private theorem resolvent (M : VonNeumannAlgebra H) (hy : Tendsto y atTop (𝓝 x))
    (hz : Tendsto z atTop (𝓝 η)) (ht : 0 < t) :
    Tendsto (fun n => UniqueCFT.Entropy.Pressure.Approximation.value M (z n) (y n) t) atTop (𝓝 (UniqueCFT.Entropy.Pressure.Approximation.value M η x t)) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    rw [value_eq] at hb
    obtain ⟨X,hX⟩ := exists_lt_of_lt_ciSup hb
    have hx := (X.val.continuous.tendsto _).comp hy
    have hs := ((star X.val).continuous.tendsto _).comp hz
    have hv : Tendsto (fun n => direct M (z n) (y n) t X) atTop (𝓝 (direct M η x t X)) :=
      ((Complex.continuous_re.continuousAt.tendsto.comp (hy.inner hx)).const_mul 2).sub
        (((hx.norm.pow 2).const_mul t).add (hs.norm.pow 2))
    exact (hv.eventually_const_lt hX).mono fun n h => h.trans_le (direct_le _ _ _ ht X)
  · intro b hb
    have hm : t * (‖x‖^2 - t*b) < complement M η x t := by
      rw [← balance_scaled M η x ht]
      exact mul_lt_mul_of_pos_left (sub_lt_sub_left (mul_lt_mul_of_pos_left hb ht) _) ht
    unfold complement at hm
    obtain ⟨Y,hY⟩ := exists_lt_of_lt_ciSup hm
    have hc : Continuous (UniqueCFT.Entropy.Pressure.Approximation.source (H := H)) := by
      unfold UniqueCFT.Entropy.Pressure.Approximation.source
      fun_prop
    have hs := (Y.val.continuous.tendsto _).comp ((hc.tendsto _).comp hz)
    have hx := (Y.val.adjoint.continuous.tendsto _).comp hy
    have hu : Tendsto (fun n => t * (‖y n‖^2 - t*b)) atTop (𝓝 (t * (‖x‖^2 - t*b))) :=
      ((hy.norm.pow 2).sub_const _).const_mul _
    have hv : Tendsto (fun n => reciprocal M (z n) (y n) t Y) atTop (𝓝 (reciprocal M η x t Y)) :=
      ((Complex.continuous_re.continuousAt.tendsto.comp (hy.inner hs)).const_mul 2).sub
        (((hs.norm.pow 2).const_mul _).add (hx.norm.pow 2))
    filter_upwards [hu.eventually_lt hv hY] with n h
    have he := h.trans_le (reciprocal_le M (z n) (y n) ht Y)
    rw [← balance_scaled M (z n) (y n) ht] at he
    have h₁ := lt_of_mul_lt_mul_left he ht.le
    apply lt_of_mul_lt_mul_left _ ht.le
    linarith only [h₁]

theorem moving (hy : Tendsto y atTop (𝓝 x)) (hz : Tendsto z atTop (𝓝 η))
    (hp : ∀ᶠ n in atTop, ‖y n‖ = 1 ∧ ‖z n‖ = 1 ∧ Prepares M (z n) (y n) C) :
    Tendsto (fun n => price M (z n) (y n)) atTop (𝓝 (price M η x)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun n => integrand (UniqueCFT.Entropy.Pressure.Approximation.value M (z n) (y n))) (f := integrand (UniqueCFT.Entropy.Pressure.Approximation.value M η x))
    (majorant (|C| *(1+log 64)))
    (.of_forall fun n => (integrand_continuousOn M (z n) (y n)).aestronglyMeasurable measurableSet_Ioi)
    ?_ (integrable_majorant _) ?_
  · filter_upwards [hp] with n hn
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using prepared_bound hn.2.1 hn.1 hn.2.2 ht
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (resolvent M hy hz ht).sub_const _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Reference

/-! Close the epigraph on prepared vectors. Lower semicontinuity
preserves upper bounds, while every continuous Gibbs test also
survives the closure. Both properties are needed for clipping. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Reference

open Filter MeasureTheory Real Set
open Refined.Dual (prepared_finite)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω η x : H} {a b C : ℝ}

def graph (M : VonNeumannAlgebra H) (Ω : H) : Set (H × ℝ) :=
  {p | ‖p.1‖ = 1 ∧ (∃ C, Prepares M Ω p.1 C) ∧ price M Ω p.1 ≤ p.2}

def Pays (M : VonNeumannAlgebra H) (Ω x : H) (a : ℝ) := (x,a) ∈ closure (graph M Ω)

theorem pays (hx : ‖x‖ = 1) (hp : Prepares M Ω x C) : Pays M Ω x (price M Ω x) :=
  subset_closure ⟨hx,⟨C,hp⟩,le_rfl⟩

theorem pays_limit {ι : Type*} {l : Filter ι} [l.NeBot] {y : ι → H} {d : ι → ℝ}
    (hy : Tendsto y l (𝓝 x)) (hd : Tendsto d l (𝓝 a))
    (h : ∀ᶠ i in l, Pays M Ω (y i) (d i)) : Pays M Ω x a :=
  isClosed_closure.mem_of_tendsto (hy.prodMk_nhds hd) h

theorem Pays.mono (h : Pays M Ω x a) (hab : a ≤ b) : Pays M Ω x b := by
  obtain ⟨p,hp,ht⟩ := mem_closure_iff_seq_limit.mp h
  have hb : Tendsto (fun n => (p n).2 + (b-a)) atTop (𝓝 b) := by
    have ht' : Tendsto (fun n => (p n).2) atTop (𝓝 a) := ht.snd_nhds
    simpa only [show a + (b-a) = b by linarith] using ht'.add_const (b-a)
  refine pays_limit ht.fst_nhds hb (.of_forall fun n => subset_closure ?_)
  exact ⟨(hp n).1,(hp n).2.1,(hp n).2.2.trans (le_add_of_nonneg_right (sub_nonneg.mpr hab))⟩

theorem Pays.lower (h : Pays M Ω x a) {f : H → ℝ} (hf : Continuous f)
    (hg : ∀ {z : H} {C : ℝ}, ‖z‖ = 1 → Prepares M Ω z C → f z ≤ price M Ω z) : f x ≤ a := by
  obtain ⟨p,hp,ht⟩ := mem_closure_iff_seq_limit.mp h
  refine le_of_tendsto_of_tendsto' ((hf.tendsto _).comp ht.fst_nhds) ht.snd_nhds ?_
  intro n
  obtain ⟨hz,⟨C,hC⟩,hle⟩ := hp n
  exact (hg hz hC).trans hle

theorem Pays.upper (h : Pays M Ω x a) (hΩ : ‖Ω‖ = 1) (hx : ‖x‖ = 1) :
    price M Ω x ≤ a := by
  obtain ⟨p,hp,ht⟩ := mem_closure_iff_seq_limit.mp h
  refine le_of_forall_pos_le_add fun ε hε =>
    (Relative.lower (M := M) (C := a+ε) ht.fst_nhds tendsto_const_nhds (fun n => (hp n).1)
      (fun _ => hΩ) hx hΩ (fun n => prepared_finite hΩ (hp n).1 (hp n).2.1.choose_spec) ?_).2
  filter_upwards [ht.snd_nhds.eventually_lt_const (show (x,a).2 < a+ε from
    lt_add_of_pos_right _ hε)] with n hn
  exact (hp n).2.2.trans hn.le

def Covers (M : VonNeumannAlgebra H) (Ω η : H) (a : ℝ) (L : H → ℝ) : Prop :=
  ∀ Y ∈ M.commutant, ‖Y η‖ = 1 → Pays M Ω (Y η) (a * price M η (Y η) + L (Y η))

theorem Covers.apply {L : H → ℝ} (h : Covers M Ω η a L) (hl : Continuous L)
    (hη : ‖η‖ = 1) (hx : ‖x‖ = 1) (hp : Prepares M η x C) :
    Pays M Ω x (a * price M η x + L x) := by
  obtain ⟨y,hy,hr,he⟩ := exterior_limit hp hx hη
  refine pays_limit hy ((hr.const_mul a).add ((hl.tendsto _).comp hy)) ?_
  filter_upwards [he] with n hn
  obtain ⟨hh,Y,hY,he⟩ := hn
  change Pays M Ω (y n) (a * price M η (y n) + L (y n))
  rw [← he] at hh ⊢
  exact h Y hY hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Reference
end
