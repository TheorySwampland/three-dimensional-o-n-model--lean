module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spatial.Grid

/-! Obtain uniform physical clearances from finitely many strict point inequalities. These clearances work for all microscopic representatives. -/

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

open Set

def Clear (X : ι → Point 2) (t : ℝ) :=
  ∀ i j, i ≠ j → t < dist (X i) (X j)

theorem clear_small [Finite ι] (h : Function.Injective X) :
    ∀ᶠ t in 𝓝 (0:ℝ), Clear X t := by
  unfold Clear
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases he : i = j
  · exact Eventually.of_forall fun _ hn => (hn he).elim
  exact (gt_mem_nhds (dist_pos.mpr (h.ne he))).mono fun _ ht _ => ht

theorem Lift.gap [Finite ι] (hx : Lift f v x X) (h : Clear X t) :
    ∀ᶠ a in f, Scale.Gap (x a) (t*(2:ℝ)^(v a)) := by
  unfold Scale.Gap
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases he : i = j
  · exact Eventually.of_forall fun _ hn => (hn he).elim
  filter_upwards [(hx.dist i j).eventually (lt_mem_nhds (h i j he))] with a ha _
  exact ((lt_div_iff₀ (by positivity : (0:ℝ) < 2^(v a))).mp ha).le

structure Projection where
  n : Normal
  height : Point 2 → ℝ
  cont : Continuous height
  value : ∀ (v : ℕ) (x : Site), height (point v x) = (n.ht x:ℝ)/2^v

def axis (j : Fin 3) : Projection where
  n := Normal.axis j
  height x := 2*x j
  cont := continuous_const.mul (continuous_apply _)
  value v x := by rw [point_apply,Normal.axis_ht]; push_cast; ring

def diagonal (h : j ≠ k) : Projection where
  n := Normal.diag j k h 1 (Or.inl rfl)
  height x := x j + x k
  cont := (continuous_apply _).add (continuous_apply _)
  value v x := by rw [point_apply,point_apply,Normal.diag_ht,one_mul,Int.cast_add,add_div]

variable {p : Projection} {P : ι → Prop} {u : ℝ}

def Cuts (p : Projection) (P : ι → Prop) (u : ℝ) (X : ι → Point 2) (t : ℝ) :=
  (∀ i, P i → u + 4*t < p.height (X i)) ∧
    (∀ i, ¬P i → p.height (X i) + 4*t < u)

theorem Cuts.small [Finite ι] (h : Cuts p P u X 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), Cuts p P u X t := by
  unfold Cuts
  refine (eventually_all.mpr fun i => ?_).and (eventually_all.mpr fun i => ?_)
  · by_cases hp : P i
    · exact ((show Continuous (fun t : ℝ => u+4*t) by fun_prop).continuousAt.eventually
        (gt_mem_nhds (h.1 i hp))).mono fun _ h _ => h
    exact Eventually.of_forall fun _ hi => (hp hi).elim
  by_cases hp : P i
  · exact Eventually.of_forall fun _ hi => (hi hp).elim
  exact ((show Continuous (fun t : ℝ => p.height (X i)+4*t) by fun_prop).continuousAt.eventually
    (gt_mem_nhds (h.2 i hp))).mono fun _ h _ => h

theorem Lift.project (hx : Lift f v x X) (p : Projection) (i : ι) :
    Tendsto (fun a => (p.n.ht (x a i):ℝ)/2^(v a)) f (𝓝 (p.height (X i))) := by
  simpa only [Function.comp_def,p.value] using (p.cont.tendsto _).comp (hx i)

theorem Lift.cut [Finite ι] (hx : Lift f v x X) (hc : Cuts p P u X t) :
    ∀ᶠ a in f, Word.Cut p.n P (t*(2:ℝ)^(v a)) (u*2^(v a)) (x a) := by
  unfold Word.Cut
  refine (eventually_all.mpr fun i => ?_).and (eventually_all.mpr fun i => ?_)
  · by_cases hi : P i
    · filter_upwards [(hx.project p i).eventually (lt_mem_nhds (hc.1 i hi))] with a h _
      rw [← mul_assoc,← add_mul]
      exact ((lt_div_iff₀ (by positivity : (0:ℝ)<2^(v a))).mp h).le
    exact Eventually.of_forall fun _ h => (hi h).elim
  by_cases hi : P i
  · exact Eventually.of_forall fun _ h => (h hi).elim
  have he := (lt_sub_iff_add_lt.mpr (hc.2 i hi))
  filter_upwards [(hx.project p i).eventually (gt_mem_nhds he)] with a h _
  have h₁ := (div_lt_iff₀ (by positivity : (0:ℝ)<2^(v a))).mp h
  rw [sub_mul,mul_assoc] at h₁
  exact (lt_sub_iff_add_lt.mp h₁).le

theorem choose [Finite ι] (hi : Function.Injective X) (hc : Cuts p P u X 0) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ Clear X t ∧ Cuts p P u X t := by
  have hh := (eventually_lt_nhds (by norm_num : (0:ℝ)<1)).and ((clear_small hi).and hc.small)
  obtain ⟨t,ht,ht',h₁,h₂⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioi 0 from self_mem_nhdsWithin).and
    (hh.filter_mono (nhdsWithin_le_nhds (s := Ioi 0)))).exists
  exact ⟨t,ht,ht'.le,h₁,h₂⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spatial
end
