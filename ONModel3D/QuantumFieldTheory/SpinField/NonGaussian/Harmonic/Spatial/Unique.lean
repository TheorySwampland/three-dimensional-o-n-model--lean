module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spatial.Perturb

/-! The separated word is independent of the chosen site representatives. First resolve a tied projection by a fixed small motion, then send its size to zero. -/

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

theorem floor_limit (hv : Tendsto v f atTop) (hs : 0 < s) :
    Tendsto (fun a => ((-↑⌊s*2^(v a)⌋₊:ℤ):ℝ) / 2^(v a)) f (𝓝 (-s)) := by
  have ht : Tendsto (fun a => (↑⌊s*2^(v a)⌋₊:ℝ) / 2^(v a)) f (𝓝 s) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (show Tendsto (fun a => s-unit (v a)) f (𝓝 s) by simpa using (unit_zero hv).const_sub s) tendsto_const_nhds ?_ ?_
    · intro a
      rw [le_div_iff₀ (by positivity),sub_mul,unit,inv_mul_cancel₀ (by positivity)]
      linarith only [Nat.lt_floor_add_one (s*2^(v a))]
    intro a
    exact (div_le_iff₀ (by positivity)).mpr (Nat.floor_le (by positivity))
  simpa only [Int.cast_neg,Int.cast_natCast,neg_div] using ht.neg

variable [Fintype ι] {q : ι → Label}

theorem Sequence.pass (h : Sequence ν η f v) (q : ι → Label) (hi : Function.Injective X)
    {p : Projection} {P : ι → Prop} [DecidablePred P] {u : ℝ} (hc : Cuts p P u X 0)
    (hr : ∀ᶠ s in 𝓝[>] (0:ℝ), Rigid ν f v q (displaced p P (-s) X)) :
    Rigid ν f v q X := by
  intro x y hx hy
  obtain ⟨K,hK,he⟩ := h.cost q hi hc
  rw [Same,Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨s,hs,hg,hR⟩ := ((show ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s from self_mem_nhdsWithin).and
    (((eventually_lt_nhds (by positivity : 0 < ε/(4*K))).filter_mono
      nhdsWithin_le_nhds).and hr)).exists
  have htt := (lt_div_iff₀ (by positivity : 0 < 4*K)).mp hg
  let m := fun a => ⌊s*2^(v a)⌋₊
  have hd := floor_limit h.grows hs
  have hh := hR _ _ (hx.move p P hd) (hy.move p P hd)
  rw [Same,Metric.tendsto_nhds] at hh
  filter_upwards [he x hx,he y hy,hh (ε/2) (by positivity)] with a h₁ h₂ h₃
  have h₄ : K*((m a:ℝ)/2^(v a)) ≤ K*s := mul_le_mul_of_nonneg_left
    ((div_le_iff₀ (by positivity)).mpr (Nat.floor_le (by positivity))) hK.le
  rw [Real.dist_eq,sub_zero] at h₃ ⊢
  have h₅ : |read ν v q (move p P (fun a => -(m a:ℤ)) x) a -
      read ν v q (move p P (fun a => -(m a:ℤ)) y) a| < ε/2 := h₃
  have hx' : |read ν v q x a - read ν v q (move p P (fun a => -(m a:ℤ)) x) a| ≤ K*s :=
    (h₁ _).trans h₄
  have hy' : |read ν v q y a - read ν v q (move p P (fun a => -(m a:ℤ)) y) a| ≤ K*s :=
    (h₂ _).trans h₄
  rw [abs_lt] at h₅ ⊢
  rw [abs_le] at hx' hy'
  constructor <;> linarith only [h₅,hx',hy',htt]

theorem Sequence.rigid (h : Sequence ν η f v) (q : ι → Label) (hi : Function.Injective X) :
    Rigid ν f v q X := by
  revert hi
  refine WellFounded.induction (C := fun Y => Function.Injective Y → Rigid ν f v q Y) (measure fun Y : ι → Point 2 => (equalities Y).card).wf X ?_
  intro X ih hi
  by_cases he : Regular X
  · exact h.regular_word q hi he
  obtain ⟨p,P,hP,u,hc,hr⟩ := reduce hi he
  exact h.pass q hi hc (hr.mono fun _ hh => ih _ hh.2 hh.1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spatial
end
