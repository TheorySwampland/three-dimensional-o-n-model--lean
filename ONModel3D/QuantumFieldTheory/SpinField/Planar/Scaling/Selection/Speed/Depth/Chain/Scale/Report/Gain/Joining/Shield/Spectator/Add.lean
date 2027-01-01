module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Open
import Mathlib.Tactic.Ring

/-! The zero test and finite sums of transported readings. Both the untouched and the active cases use the same bookkeeping. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator

open Critical StatisticalMechanics Stress.Fixed NonGaussian MeasureTheory Finset
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {P Q : Set Site} {X Y U V Z : Observable}
    {K M L N : ℝ}

variable {I : Type} {f g v : I → Observable}

theorem Plain.add (h : Plain ν P f K) (k : Plain ν P g L) :
    Plain ν P (fun i => f i + g i) (K+L) := by
  obtain ⟨Y,hy,he⟩ := h
  obtain ⟨Z,hz,hh⟩ := k
  exact ⟨Y+Z,fun σ => (abs_add_le _ _).trans (add_le_add (hy σ) (hz σ)),fun i =>
    (he i).add (hh i)⟩

theorem Plain.zero : Plain ν P (fun _ : I => 0) 0 :=
  ⟨0,fun _ => abs_zero.le,fun _ => .refl (.of_continuous continuous_const) (fun _ _ _ => rfl)⟩

theorem Plain.sum {ι : Type} (J : Finset ι) {F : ι → I → Observable} {C : ι → ℝ}
    (h : ∀ j ∈ J, Plain ν P (F j) (C j)) :
    Plain ν P (fun i => ∑ j ∈ J, F j i) (∑ j ∈ J, C j) := by
  induction J using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact Plain.zero
  | @insert j J hj ih =>
    simp only [sum_insert hj]
    exact (h _ (mem_insert_self ..)).add (ih fun _ hk => h _ (mem_insert_of_mem hk))

theorem Opened.add (h : Opened ν P v f K) (k : Opened ν P v g L)
    (hv : ∀ i, IsBoundedObservable (v i)) :
    Opened ν P v (fun i => f i + g i) (K+L) := by
  refine ⟨add_nonneg h.pos k.pos,fun i => (h.raw i).add (k.raw i),
    fun i _ _ e => congrArg₂ (· + ·) (h.localizes i e) (k.localizes i e),?_⟩
  intro Z M hm hz hb hs
  obtain ⟨X,hx,hx',hx''⟩ := h.dual Z M hm hz hb hs
  obtain ⟨Y,hy,hy',hy''⟩ := k.dual Z M hm hz hb hs
  refine ⟨X+Y,hx.add hy,fun σ => ?_,fun i => ?_⟩
  · rw [add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hx' σ) (hy' σ))
  have hZ : IsBoundedObservable Z := ⟨hz,M,hb⟩
  have hX : IsBoundedObservable X := ⟨hx,_,hx'⟩
  have hY : IsBoundedObservable Y := ⟨hy,_,hy'⟩
  simp only [Pi.add_apply,add_mul,mul_add]
  exact (integral_add (((h.raw i).mul hZ).integrable ν) (((k.raw i).mul hZ).integrable ν)).trans
    ((congrArg₂ (· + ·) (hx'' i) (hy'' i)).trans
      (integral_add (((hv i).mul hX).integrable ν) (((hv i).mul hY).integrable ν)).symm)

theorem Opened.zero : Opened ν P v (fun _ => 0) 0 := by
  refine ⟨le_rfl,fun _ => .of_continuous continuous_const,fun _ _ _ _ => rfl,
    fun _ _ _ _ _ _ => ⟨0,measurable_const,?_,?_⟩⟩
  · simp
  simp

theorem Opened.sum {ι : Type} (J : Finset ι) {F : ι → I → Observable} {C : ι → ℝ}
    (h : ∀ j ∈ J, Opened ν P v (F j) (C j)) (hv : ∀ i, IsBoundedObservable (v i)) :
    Opened ν P v (fun i => ∑ j ∈ J, F j i) (∑ j ∈ J, C j) := by
  induction J using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact Opened.zero
  | @insert j J hj ih =>
    simp only [sum_insert hj]
    exact (h _ (mem_insert_self ..)).add (ih fun _ hk => h _ (mem_insert_of_mem hk)) hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator
end
