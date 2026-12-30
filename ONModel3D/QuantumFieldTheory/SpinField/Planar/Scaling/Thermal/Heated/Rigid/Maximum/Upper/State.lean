module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum.Upper.Level
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum.Upper.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum.Peak
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Uniform control over all allowed centers and widths for one pair of outer points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress
open Stress.Fixed (Observable IsBoundedObservable)
open Detect (Row)
open NonGaussian (betaChi)
open NonGaussian.Bridge.Arm (readCharge)
open Length.Weak (level level_pos level_sq)
open Heat (cosine)
open Truncate (Strong high high_nonneg)
open Truncate.IR (response shiftedRead)
open scoped Topology

variable {β C B N D δ ε : ℝ} {μ : Collision.State} {a b x y z : Site}
    {R r T n J k : ℕ} {l : Observable → ℝ}

def Distant (T : ℕ) (a b : Site) :=
  ∀ z ∈ box T, Remote T (a-z) (b-z)

theorem available :
    ∃ t : ℕ, 2 ≤ t ∧ ∃ A > (0:ℝ), ∀ β μ, Row β μ →
      ∀ T : ℕ, t ≤ T → ((1024*T:ℕ):ℝ) * m β ≤ 1 →
      ∀ a b, Distant T a b → ∀ n : ℕ, 0 < n → Available β μ a b n T A := by
  obtain ⟨C,hC,_,hc,_⟩ := Insertion.interiors Current.bounded_twist
  obtain ⟨B,hB,hb⟩ := expect_bound
  obtain ⟨t,ht,D,hD,hd⟩ := denominator
  have hc' := zero_lt_one.trans_le hC
  have hb' := zero_lt_one.trans_le hB
  refine ⟨t,ht,2*C^3*D+B,by positivity,fun β μ hμ T hT hm a b ha n hn => ?_⟩
  have hp (z : Site) (hz : z ∈ box T) := hd β μ hμ T hT hm
    _ (ha _ hz).left _ (ha _ hz).right
  refine ⟨hμ,?_,fun z hz => (ha z hz).reader (by omega) hμ,?_⟩
  · simpa only [sub_zero] using (hp 0 (mem_box_norm.mpr (by simp))).1
  intro z hz R hl hu
  have hR := hn.trans_le hl
  exact (ha z hz).strong hμ hc'.le (hc _ _ hμ) hR hu hb'.le (hb _ _ hμ _ hR)
    hD.le (hp _ hz).1 (hp _ hz).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum
end
