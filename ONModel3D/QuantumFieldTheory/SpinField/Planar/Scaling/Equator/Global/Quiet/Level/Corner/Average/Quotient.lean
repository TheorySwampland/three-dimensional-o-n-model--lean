module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Average.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Average.Match
import Mathlib.Tactic.Linarith

/-! For the averaged response the separated changes need only be tested
on a base profile vanishing in the intervening band. A displacement of
the centre and a change in radius match the two separating values.
Uniform continuity of the averaged response removes the remaining error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Average

open Filter MeasureTheory Set
open scoped Topology

variable {a b c d s t h B C K L ε α β : ℝ} {η F G U V P : ℝ → ℝ}

variable {ρ : ℝ → C(Circle, ℝ) → ℝ} {f g u v : C(Circle, ℝ)}

/-- Moving the centre acts to first order by adding a first harmonic. -/
def Moves (ρ : ℝ → C(Circle, ℝ) → ℝ) (a b : ℝ) : Prop :=
  ∀ (f : C(Circle, ℝ)) (v : ℂ), ∀ ε : ℝ, 0 < ε → ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ r ∈ Ioo a b,
    ρ r (h • (f + tilt v - ContinuousMap.const _ ε)) ≤ ρ r (h • f) ∧
    ρ r (h • f) ≤ ρ r (h • (f + tilt v + ContinuousMap.const _ ε))

/-- The supermodular inequality with a fixed gap between the two changes. -/
def GapSuper (ρ : ℝ → C(Circle, ℝ) → ℝ) (η : ℝ → ℝ) : Prop :=
  ∀ (u f g : C(Circle, ℝ)) (z : Circle) (r s : ℝ), 0 ≤ r → r < s → s ≤ 2 → 0 ≤ f → 0 ≤ g →
    (∀ w, r < dist w z → f w = 0) → (∀ w, dist w z < s → g w = 0) →
    (∀ w, r < dist w z → dist w z < s → u w = 0) → Super ρ η u f g

theorem OrderedLayer.move (l : OrderedLayer ρ B) (w : Window η a b K) (hm : Moves ρ a b)
    (f : C(Circle, ℝ)) (v : ℂ) :
    Tendsto (fun h => variation ρ η h (f + tilt v) - variation ρ η h f)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨d,hd,hd'⟩ := choose_error (K*B) (half_pos hε)
  let p := f + tilt v
  filter_upwards [self_mem_nhdsWithin,hm f v d hd] with h hh hi
  have hl := l.mono w hh (f := p - ContinuousMap.const _ d) (g := f) fun r hr => (hi r hr).1
  have hu := l.mono w hh (f := f) (g := p + ContinuousMap.const _ d) fun r hr => (hi r hr).2
  have h₁ := l.compare w hh hd.le (f := p) (g := p - ContinuousMap.const _ d) fun z => by
    rw [ContinuousMap.sub_apply,ContinuousMap.const_apply,sub_add_cancel]
  have h₂ := l.compare w hh hd.le (f := p + ContinuousMap.const _ d) (g := p) fun _ => le_rfl
  rw [Real.dist_eq,sub_zero,abs_lt]
  change -ε < variation ρ η h p - variation ρ η h f ∧ variation ρ η h p - variation ρ η h f < ε
  constructor <;> linarith only [hε,hd',hl,hu,h₁,h₂]

private theorem all_bases (l : OrderedLayer ρ B) (w : Window η a b K)
    (hη : ContDiff ℝ 1 η) (hm : Moves ρ a b) (hg : GapSuper ρ η)
    (u f g : C(Circle, ℝ)) (z : Circle) (r s : ℝ) (hrs : r < s) (hf : 0 ≤ f) (hn : 0 ≤ g)
    (h₁ : ∀ w, r < dist w z → f w = 0) (h₂ : ∀ w, dist w z < s → g w = 0) :
    Super ρ η u f g := by
  by_cases hr : 0 ≤ r
  · by_cases hs : s ≤ 2
    · obtain ⟨k,hk,hk'⟩ := exists_between hrs
      obtain ⟨c,v,hv⟩ := match_profile u z k
      let p := u - ContinuousMap.const Circle c - tilt v
      have ha : Super ρ η p f g := by
        refine Super.close l w fun d hd => ?_
        obtain ⟨q,hq,i,j,hi,hij,hj,hq'⟩ := cut_profile hk hk' hv hd
        exact ⟨q,hq,hg q f g z i j (hr.trans hi) hij (hj.trans hs) hf hn
          (fun x hx => h₁ x (hi.trans_lt hx)) (fun x hx => h₂ x (hx.trans_le hj)) hq'⟩
      have hb := ha.translate (fun q => l.move w hm q v)
      have hc := hb.translate (fun q => l.variation_shift w hη q c)
      rwa [show p + tilt v = u - ContinuousMap.const Circle c from sub_add_cancel ..,
        sub_add_cancel] at hc
    have he : g = 0 := by
      ext x
      apply h₂
      have hd : dist x z ≤ 2 := by
        change dist (x:ℂ) (z:ℂ) ≤ 2
        rw [Complex.dist_eq]
        exact (norm_sub_le ..).trans (by rw [Circle.norm_coe,Circle.norm_coe]; norm_num)
      exact hd.trans_lt (not_le.mp hs)
    rw [he]
    intro ε hε
    exact Eventually.of_forall fun _ => by simp only [add_zero]; exact le_add_of_nonneg_right hε.le
  have he : f = 0 := by
    ext x
    exact h₁ x ((not_le.mp hr).trans_le dist_nonneg)
  rw [he]
  intro ε hε
  refine Eventually.of_forall fun h => ?_
  rw [add_zero,add_comm (variation ρ η h u)]
  exact le_add_of_nonneg_right hε.le

theorem OrderedLayer.quotient (l : OrderedLayer ρ B) (w : Window η a b K)
    (hη : ContDiff ℝ 1 η) (hm : Moves ρ a b) (hg : GapSuper ρ η)
    (ht : ∀ r c f, ρ r (turned c f) = ρ r f) :
    Quotient (variation ρ η) (𝓝[>] 0) (-∫ r, deriv η r * ρ r 0) := by
  refine ⟨tendsto_const_nhds.congr fun h => ?_,fun f g hfg => ?_,fun c f => ?_,
    l.variation_shift w hη,l.move w hm,all_bases l w hη hm hg⟩
  · rw [l.variation_eq w,smul_zero,sub_self,mul_zero]
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact l.mono_profile w hh hfg
  · refine tendsto_const_nhds.congr fun h => ?_
    rw [l.variation_eq w,l.variation_eq w,show h • turned c f = turned c (h • f) from rfl,
      show (fun r => ρ r (turned c (h • f))) = (fun r => ρ r (h • f)) from funext fun r => ht r _ _,
      sub_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Average
