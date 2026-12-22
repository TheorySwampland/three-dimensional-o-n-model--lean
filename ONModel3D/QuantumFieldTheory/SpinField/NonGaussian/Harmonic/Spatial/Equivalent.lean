module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spatial.Shift

/-! Microscopic motions below a strict cut do not change a limiting word. Costs are applied to two outward translations to allow either sign of the displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spatial

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.LatticeMaximalCorrelation (Normal)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (latticePoint translationSite norm_latticePoint_translationSite_sub_le)
open Long.Profile (Selected)
open scoped Topology
variable {α : Type*} {ι : Type} {f : Filter α}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {v : α → ℕ} {X Y : ι → Point 2}
    {x y z : α → ι → Site} {s t δ C η : ℝ} {i : ι} {j k : Fin 3}

variable {p : Projection} {P : ι → Prop} [DecidablePred P]
  {u : ℝ} {m : α → ℕ} {d : α → ℤ}
variable [Fintype ι] {q : ι → Label}

def Same (ν : ProbabilityMeasure (SpinConfiguration 2)) (f : Filter α) (v : α → ℕ)
    (q : ι → Label) (x y : α → ι → Site) :=
  Tendsto (fun a => read ν v q x a - read ν v q y a) f (𝓝 0)

theorem Same.symm (h : Same ν f v q x y) : Same ν f v q y x := by
  unfold Same at *
  simpa only [neg_sub,neg_zero] using h.neg

theorem Same.trans (h : Same ν f v q x y) (g : Same ν f v q y z) : Same ν f v q x z := by
  unfold Same at *
  simpa only [sub_add_sub_cancel,add_zero] using h.add g

theorem Same.refl (ν : ProbabilityMeasure (SpinConfiguration 2)) (f : Filter α) (v : α → ℕ)
    (q : ι → Label) (x : α → ι → Site) : Same ν f v q x x := by
  simp only [Same,sub_self]
  exact tendsto_const_nhds

theorem Sequence.outward (h : Sequence ν η f v) (q : ι → Label) (hi : Function.Injective X)
    (hc : Cuts p P u X 0) (hx : Lift f v x X)
    (hm : Tendsto (fun a => (m a:ℝ)/2^(v a)) f (𝓝 0)) :
    Same ν f v q x (move p P (fun a => -(m a:ℤ)) x) := by
  obtain ⟨K,_,he⟩ := h.cost q hi hc
  refine squeeze_zero_norm' ?_ (show Tendsto (fun a => K*((m a:ℝ)/2^(v a))) f (𝓝 0) by
    simpa only [mul_zero] using hm.const_mul K)
  filter_upwards [he x hx] with a ha
  rw [Real.norm_eq_abs]
  exact ha (m a)

theorem positive_step (hd : Tendsto (fun a => (d a:ℝ)/2^(v a)) f (𝓝 0)) :
    Tendsto (fun a => ((d a).toNat:ℝ)/2^(v a)) f (𝓝 0) := by
  have he (a : α) : ((d a).toNat:ℝ)/2^(v a) = max ((d a:ℝ)/2^(v a)) 0 := by
    rcases le_total 0 (d a) with ha|ha
    · rw [← Int.cast_natCast,Int.toNat_of_nonneg ha,max_eq_left]
      exact div_nonneg (by exact_mod_cast ha) (by positivity)
    rw [Int.toNat_of_nonpos ha,Nat.cast_zero,zero_div,max_eq_right]
    exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast ha) (by positivity)
  simp_rw [he]
  simpa using hd.max (tendsto_const_nhds (x := (0:ℝ)))

theorem Sequence.shift (h : Sequence ν η f v) (q : ι → Label) (hi : Function.Injective X)
    (hc : Cuts p P u X 0) (hx : Lift f v x X)
    (hd : Tendsto (fun a => (d a:ℝ)/2^(v a)) f (𝓝 0)) :
    Same ν f v q x (move p P d x) := by
  have ht : Tendsto (fun a => ((-d a:ℤ):ℝ)/2^(v a)) f (𝓝 0) := by
    simpa only [Int.cast_neg,neg_div,neg_zero] using hd.neg
  have he : move p P (fun a => -((d a).toNat:ℤ)) (move p P d x) =
      move p P (fun a => -((-d a).toNat:ℤ)) x := by
    funext a i
    by_cases hp : P i
    · simp only [move,Word.splitSites,ite_eq_left hp]
    simp only [move,Word.splitSites,ite_eq_right hp,← add_assoc,← add_smul]
    rw [show -((d a).toNat:ℤ)+d a = -((-d a).toNat:ℤ) by omega]
  have hb := h.outward q hi hc (hx.still p P hd) (positive_step hd)
  rw [he] at hb
  exact (h.outward q hi hc hx (positive_step ht)).trans hb.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spatial
end
