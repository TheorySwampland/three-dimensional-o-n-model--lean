module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Line
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Thin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Seminorm

/-! The three directional derivatives use a common mesh. Their
sum is the insertion of one local signed divergence. Vanishing of
its ordinary mirror norms is enough even in the presence of an
arbitrary unbounded set of exterior angular observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic

open Filter QFTInfra.Foundation
open scoped Topology
open Stress.Fixed (IsBoundedObservable prediction_add_le)
open Stress.Fixed renaming Observable → Probe
open Stress.Fixed.Gap.Report renaming Test → TestBound

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {p : ℕ}
    {A B : ℝ} {X Y : ι → Probe}

theorem Widths.add (h : Widths l N p A X) (h' : Widths l N p B Y) :
    Widths l N p (A+B) (fun i => X i + Y i) := by
  intro a ha hu
  filter_upwards [h a ha hu,h' a ha hu] with i hi hj
  refine ⟨hi.1.add hj.1,fun _ _ he => congrArg₂ (· + ·) (hi.2.1 he) (hj.2.1 he),?_⟩
  refine (mul_le_mul_of_nonneg_left (prediction_add_le hi.1 hj.1 _)
    (by positivity : 0 ≤ a^p)).trans ?_
  rw [mul_add]
  exact add_le_add hi.2.2 hj.2.2

private theorem value_plus {m : ℕ} {H Y W : Probe} {X : Fin m → Probe} {x : Fin m → Site}
    (hX : ∀ i, IsBoundedObservable (X i)) (k : Fin m)
    (hy : IsBoundedObservable Y) (hw : IsBoundedObservable W) (hh : IsBoundedObservable H) :
    value H x (Function.update X k (Y+W)) =
      value H x (Function.update X k Y) + value H x (Function.update X k W) := by
  have he := value_sub (x := x) hX k (hy.add hw) hw hh
  rw [add_sub_cancel_right] at he
  exact sub_eq_iff_eq_add.mp he

namespace Parallel.Experiment

variable {U : Ultrafilter ι} {V : Ultrafilter (ℝ × ι)} {Z : Experiment ι}
    {C : ℝ} {d : ℕ} {s : Marks} {t : ℝ} {v : Point 2}

def divergence (Z : Experiment ι) (z : ℝ × ι) : Probe :=
  Z.shifted 0 z + Z.shifted 1 z + Z.shifted 2 z

def Divergence (Z : Experiment ι) (V : Ultrafilter (ℝ × ι)) : Prop :=
  Thin (V : Filter (ℝ × ι)) (Z.N ∘ Prod.snd) Z.divergence

theorem Fits.divergence_priced (h : Z.Fits l p d A B C)
    (hb : Current.BoundedTwist) (hc : 0 < C)
    (hV : (V : Filter (ℝ × ι)) ≤ (𝓝[>] (0:ℝ)).curry l) :
    Walk.Priced (V : Filter (ℝ × ι)) (Z.N ∘ Prod.snd) Z.divergence := by
  obtain ⟨K,hK,h₀⟩ := h.shift_price hb hc hV 0
  obtain ⟨L,hL,h₁⟩ := h.shift_price hb hc hV 1
  obtain ⟨M,hM,h₂⟩ := h.shift_price hb hc hV 2
  exact ⟨4,K+L+M,by positivity,(h₀.add h₁).add h₂⟩

theorem head (Z : Experiment ι) (s : Marks) (i : ι) (R : Probe) :
    Function.update (Z.fresh s 0 i) 0 R =
      (Fin.cons R (Z.letters s i) : Fin (s.length+2+1) → Probe) := by
  funext k
  cases k using Fin.cases with
  | zero => rw [Function.update_self]; rfl
  | succ k => simp [fresh]

theorem Fits.divergence_sum (h : Z.Fits (U : Filter ι) p d A B C)
    (hb : Current.BoundedTwist) (hw : ∀ i, TestBound (Z.W i) 1)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hV : (V : Filter (ℝ × ι)) ≤ (𝓝[>] (0:ℝ)).curry (U : Filter ι))
    (hd : Distinct s) (hi : Within shell s) (ht : Z.RegularTime t) (hv : v ∈ Z.free s t)
    (hz : Z.Divergence V) : ∑ j, Z.gradient V s t j v = 0 := by
  have hI : Tendsto Prod.snd (V : Filter (ℝ × ι)) (U : Filter ι) :=
    tendsto_snd.mono_left (hV.trans curry_le_prod)
  have hp (j) : Walk.Priced (V : Filter (ℝ × ι)) (Z.N ∘ Prod.snd) (Z.shifted j) :=
    ⟨4,h.shift_price hb hC hV j⟩
  have hc (j) := h.column_limit hb hw hA hB hC hI (hp j) hd hi ht hv
  obtain ⟨r,hr,hu,he⟩ := h.inlet_clear hd hi ht hv
  have hX (k) := (h.fresh_price hA hB hC s 0 k).extend (𝓝[>] (0:ℝ))
  have hY (k) : Walk.Priced (V : Filter (ℝ × ι)) (Z.N ∘ Prod.snd)
      (fun z => Z.fresh s 0 z.2 k) := by
    obtain ⟨n,K,hK,hk⟩ := hX k
    exact ⟨n,K,hK,fun a ha ha' => (hk a ha ha').filter_mono hV⟩
  have hzero := Thin.erase (x := fun z : ℝ × ι => Z.inlet s t v z.2)
    (Y := fun z : ℝ × ι => Z.fresh s 0 z.2) (W := fun z : ℝ × ι => Z.W z.2)
    hz hb (h.grows.comp hI) (h.divergence_priced hb hC hV) (fun z => hw z.2)
    hY hr hu (hI.eventually he) 0
  obtain ⟨_,_,hcost⟩ := Walk.costs hY hr hu
  obtain ⟨_,_,hstep⟩ := Walk.costs (X := fun z j => Z.shifted j z) hp hr hu
  rw [Fin.sum_univ_three]
  refine tendsto_nhds_unique (((hc 0).add (hc 1)).add (hc 2)) (hzero.congr' ?_)
  filter_upwards [hcost,hstep] with z h₁ h₂
  have ha (j) := (h₂ j).1
  have hw' : IsBoundedObservable (Z.W z.2) := ⟨(hw _).1,1,(hw _).2⟩
  rw [divergence,value_plus (fun k => (h₁ k).1) _ ((ha 0).add (ha 1)) (ha 2) hw',
    value_plus (fun k => (h₁ k).1) _ (ha 0) (ha 1) hw',head,head,head]
  rfl

end Parallel.Experiment
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic
end
