module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Limit.Result

/-! Transfer the uniform row and separation estimates to the joint limit. In particular the same order constant works at every arity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Limit

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.LatticeMaximalCorrelation (Normal)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (latticePoint translationSite norm_latticePoint_translationSite_sub_le)
open Long.Profile (Selected)
open scoped Topology
variable {α : Type*} {ι : Type} {f : Filter α}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {v : α → ℕ} {X Y : ι → Point 2}
    {x y z : α → ι → Site} {s t δ C η : ℝ} {i : ι} {j k : Fin 3}

open Spatial
variable {β : Type*} {g : Filter β} {h : β → α} {D : ℝ}
variable [Fintype ι] {q : ι → Label}

open Scale (height)
open Long.Profile (gain)
variable [f.NeBot]

theorem nonneg (h : Joint ν η f v) (q : ι → Label) (hi : Function.Injective X) :
    0 ≤ value ν f v q X :=
  ge_of_tendsto (h.point q hi) (Eventually.of_forall fun _ => kernel_nonneg h.free ..)

theorem upper_along (h : Joint ν η f v) (hc : Scale.Along ν η C f v)
    (ht : 0 < t) (ht' : t ≤ 1) (q : ι → Label) (hi : Function.Injective X) (hx : Clear X t) :
    let K := C * (((Fintype.card ι:ℝ)+1)/t)^(gain η)
    value ν f v q X ≤ scale q (Real.sqrt K) K := by
  obtain ⟨P,hP,hc⟩ := hc
  refine le_of_tendsto (h.point q hi) ?_
  filter_upwards [h.grows.eventually (hc.separated (ι := ι) ht ht'),hP,
    (lift_index h.grows X).gap hx] with a ha hs hg
  exact ha hs _ hg q

theorem upper (h : Joint ν η f v) (hc : Scale.Control ν η C)
    (ht : 0 < t) (ht' : t ≤ 1) (q : ι → Label) (hi : Function.Injective X) (hx : Clear X t) :
    let K := C * (((Fintype.card ι:ℝ)+1)/t)^(gain η)
    value ν f v q X ≤ scale q (Real.sqrt K) K :=
  upper_along h (hc.along h.selected) ht ht' q hi hx

omit [f.NeBot] in
theorem projected (hx : Lift f v x X) (h : ∀ i k, i ≠ k → t < |X i j - X k j|) :
    ∀ᶠ a in f, Scale.Ordered (x a) (t*(2:ℝ)^(v a)) := by
  have he : ∀ᶠ a in f, ∀ i k, i ≠ k →
      t*(2:ℝ)^(v a) ≤ |(x a i j:ℝ) - x a k j| := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun k => ?_
    by_cases hik : i = k
    · exact Eventually.of_forall fun _ h => (h hik).elim
    filter_upwards [((hx.coord i j).sub (hx.coord k j)).abs.eventually
      (lt_mem_nhds (h _ _ hik))] with a ha _
    rw [← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ)<2^(v a))] at ha
    exact ((lt_div_iff₀ (by positivity)).mp ha).le
  exact he.mono fun _ ha => ⟨j,ha⟩

theorem ordered_along (h : Joint ν η f v) (hc : Scale.Along ν η C f v)
    (ht : 0 < t) (ht' : t ≤ 1) (q : ι → Label)
    (hx : ∀ i k, i ≠ k → t < |X i j - X k j|) :
    let K := C * (2*height (Fintype.card ι)/t)^(gain η)
    value ν f v q X ≤ scale q (Real.sqrt K) K := by
  have hi : Function.Injective X := by
    intro i k he
    by_contra hn
    have hh := hx i k hn
    rw [he,sub_self,abs_zero] at hh
    exact ht.not_ge hh.le
  obtain ⟨P,hP,hc⟩ := hc
  refine le_of_tendsto (h.point q hi) ?_
  filter_upwards [h.grows.eventually (hc.ordered (ι := ι) ht ht'),hP,
    projected (lift_index h.grows X) hx] with a ha hs hg
  exact ha hs _ hg q

theorem ordered (h : Joint ν η f v) (hc : Scale.Control ν η C)
    (ht : 0 < t) (ht' : t ≤ 1) (q : ι → Label)
    (hx : ∀ i k, i ≠ k → t < |X i j - X k j|) :
    let K := C * (2*height (Fintype.card ι)/t)^(gain η)
    value ν f v q X ≤ scale q (Real.sqrt K) K :=
  ordered_along h (hc.along h.selected) ht ht' q hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Limit
end
