module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Actual.Arc
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Concatenate the mesh intervals to cover every angular radius up to a prescribed channel power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Actual

open Filter MeasureTheory Critical NonGaussian
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Selection.Network.Eliminate (sampleMesh sampleMesh_val)
open Selection.Network.Eliminate.Origin (Middle)
open Selection.Network.Height (Hidden)
open Selection.Letter.Packet.Field.Radial (System)
open Real (log exp)
open scoped Topology Classical

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {Δ C D b W q d : ℝ} {m L a k : ℕ} {R : Spacing} {U : Set (FieldLaw 2)}

theorem cell_mul (m L a k : ℕ) : cell m L (a+k) = cell m L a*width m^k := by
  induction k with
  | zero => rw [Nat.add_zero,pow_zero,mul_one]
  | succ k ih => rw [← Nat.add_assoc,cell_next,ih,pow_succ,mul_assoc]

theorem walk {E : ℕ → Prop}
    (h : ∀ j ≤ k, ∀ i : ℕ, cell m L (a+j) ≤ i → i ≤ cell m L (a+j+1) → E i) :
    ∀ i : ℕ, cell m L a ≤ i → i ≤ cell m L a*width m^k → E i := by
  intro i hi hn
  rw [← cell_mul] at hn
  induction k with
  | zero =>
    exact h 0 le_rfl _ hi (hn.trans (by rw [cell_next]; exact Nat.le_mul_of_pos_right _ (width_pos _)))
  | succ k ih =>
    rcases le_total i (cell m L (a+k)) with hh|hh
    · exact ih (fun j hj => h j (by omega)) hh
    exact h k (Nat.le_succ _) i hh hn

/-- The condition on each ordinary level can be used on any
logarithmic window on which it holds at every level. -/
def Intervals (ν : ProbabilityMeasure Ω) (l : Filter ℕ) (m L : ℕ) (b W : ℝ) : Prop :=
  ∃ ε > (0:ℝ), ∃ E : ℕ → Prop, (∀ᶠ j in l, E j) ∧
    ∀ {d : ℝ} {a k n : ℕ}, 0 < d → d ≤ ε → (n:ℝ) ≤ d⁻¹ → n ≤ width m^k →
      (∀ j ≤ k, E (a+j)) → Wall.Scales ν (Chain.radius m L a) n b d W

theorem intervals (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (s : System Q Δ) (hR : R.val < 1/4096)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hq : 3 < q)
    (hm : Middle ν S p Q R C) (hh : Hidden hν S p Q R (2/R.val) q D) :
    ∃ b, 3 < b ∧ b ≤ 4 ∧ ∃ W > (0:ℝ), ∀ m : ℕ, 1 ≤ m → ∀ L : ℕ,
      Intervals ν (axis ν S p Q m L) m L b W := by
  obtain ⟨b,hb,hb',W,hW,U,hU,r₀,ε,hε,h⟩ :=
    Wall.scales hν Current.bounded_twist hS hp hQ s hR hC hD hq hm hh
  refine ⟨b,hb,hb'.le,W,hW,?_⟩
  intro m hm' L
  let V := fun i => law ν S (probeUnit ν S p) (sampleMesh R i) ∈ U
  let E := fun a => r₀ ≤ cell m L a ∧ ∀ i, cell m L a ≤ i → i ≤ cell m L (a+1) → V i
  have ht := Carrier.Spin.Signal.axis_width (ν := ν) (S := S) (p := p) (Q := Q) hm' L
  refine ⟨ε,hε,E,(ht.eventually_ge_atTop r₀).and (arc hν hS hp hQ s hm' hU R L),?_⟩
  intro d a k n hd hd' hn hk hE
  refine h d hd hd' _ _ (hE 0 (Nat.zero_le _)).1 hn ?_
  intro i hi hi'
  exact walk (E := V) (m := m) (L := L) (a := a) (k := k)
    (fun j hj => (hE j hj).2) i hi (hi'.trans (Nat.mul_le_mul_left _ hk))

end Actual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
