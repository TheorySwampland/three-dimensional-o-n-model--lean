module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Polar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Tail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The finite subdivision estimate. One auxiliary register suffices
for all choices of the reading with the indicated rigid comparisons. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow

open Filter MeasureTheory Real Set
open Latitude (belt widths)
open Loop (patch)
open Loop.Ratio (radius)

def Centered (F : Readout) (t : ℝ × ℝ → ℝ) (f : ℝ → ℝ) :=
  ∀ θ ∈ belt, ∀ d ∈ Icc (-(1:ℝ)/100) (1/100), ∀ᵐ r : ℝ, (θ,r) ∈ patch →
    Cap.Select.Aligned (radius (θ,r)) (t (θ,r)) (polar (θ,r) (r+d)) →
      F (θ,r) (polar (θ,r) (r+d)) = f (r+d)

def radial (f : ℝ → ℝ) (h : ℝ) (k : ℕ) (z : ℝ × ℝ) :=
  f (z.2 + pitch h k z.1) - f (z.2 - pitch h k z.1)

variable {h : ℝ} {k : ℕ}

theorem Requires.radial (hh : h ∈ Ioc (0:ℝ) (1/1000)) (hk : 1 ≤ k) :
    Requires fun t => ∀ F f, Centered F t f →
      Same (portion F h k 0 0) (Bow.radial f h k) := by
  have ha (θ : ℝ) (ht : θ ∈ belt) : pitch h k θ ∈ Icc (-(1:ℝ)/100) (1/100) :=
    ⟨(by norm_num : -(1:ℝ)/100 ≤ 0).trans (small_pitch hh hk ht).1,
      (small_pitch hh hk ht).2⟩
  have hb (θ : ℝ) (ht : θ ∈ belt) : -pitch h k θ ∈ Icc (-(1:ℝ)/100) (1/100) :=
    ⟨by linarith only [(ha θ ht).2],by linarith only [(ha θ ht).1]⟩
  refine ((Requires.polar ha).and
    (Requires.polar (d := fun θ => -pitch h k θ) hb)).mono fun _ H F f hc θ ht => ?_
  filter_upwards [hc θ ht _ (ha θ ht),hc θ ht _ (hb θ ht)] with r h₁ h₂ hr
  have hz : (θ,r) ∈ patch := ⟨ht,hr⟩
  have hm : mark 0 0 = 0 := by simp [mark]
  have hn : mark 0 (0+1) = 2*π := by simp [mark]
  rw [portion,hm,hn,full _ hr (small_pitch hh hk ht),Bow.radial,sub_eq_add_neg r]
  exact congrArg₂ (· - ·) (h₁ hz (H.1 _ hz)) (h₂ hz (H.2 _ hz))

structure Bill (F : Readout) (h : ℝ) (k : ℕ) (e a : ℕ → ℝ) (b A B : ℝ) : Prop where
  branch : ∀ j < k, ∀ i < 2^j, Branch F h k j i (e j)
  link : ∀ j < k, Bounds (a j) (Bow.link F h j)
  hinge : Bounds b (total F h k)
  leaf : ∀ i < 2^k, Leaf F h k i A B

def discrepancy (F : Readout) (f : ℝ → ℝ) (s h : ℝ) (k : ℕ) (z : ℝ × ℝ) :=
  rise (F z) z z.1 s (s+h) - radial f h k z

theorem Requires.estimate (hh : h ∈ Ioc (0:ℝ) (1/1000)) (hk : 1 ≤ k) (s : ℝ) :
    Requires fun t => ∀ F f, Congruence.Law F t → Congruence.Leg F t → Centered F t f →
      ∀ e a b A B, Bill F h k e a b A B →
        Bounds (price (fun j => 4*e j + a j) k (A+A+B) + b) (discrepancy F f s h k) := by
  refine (((Requires.radial hh hk).and (Requires.initial hh s)).and
      ((Requires.all (Requires.double hh)).and
        (Requires.all (Requires.last hh hk)))).mono fun _ H F f hc hl hf e a b A B hb => ?_
  have ht := tree (u := portion F h k) (v := revised F h k)
    (e := fun j => 4*e j) (a := a) (k := k) (b := A+A+B)
    (fun j hj i hi => (hb.branch j hj i hi).bound)
    (fun j hj => (hb.link j hj).replace (adjusted (H.2.1 j F hc hl) k))
    (fun i hi => ((hb.leaf i hi).bound (H.2.2 i F hc)).congr fun z _ => by rw [at_last])
  refine (ht.add hb.hinge).neg.replace fun θ hθ => ?_
  filter_upwards [H.1.1 F f hf θ hθ,H.1.2 F hc θ hθ] with r hr hi hw
  rw [discrepancy,hi hw,hr hw,at_zero]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow
end
