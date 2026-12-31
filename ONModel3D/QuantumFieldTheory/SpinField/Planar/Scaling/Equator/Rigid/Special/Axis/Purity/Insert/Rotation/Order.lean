module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Genuine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Keep the absolute estimate on the later insertion. Combining it
with the exchange error bounds either order separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert

open Filter MeasureTheory StatisticalMechanics NonGaussian CenterPlane
open Stress.Fixed (IsBoundedObservable Observable prediction)
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Plane (Whole step step_norm step_positive rowOn)
open Equator.Plane.Bridge (Config)
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex

local notation "evolve" => Equator.Loop.Time.Light.Plane.forward

variable {ν : ProbabilityMeasure Config}

namespace Rotation

variable {W : Ultrafilter (ℕ × ℕ)}

theorem order (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r R a s c : ℕ) (j : Fin 3) (m : ℤ) (side : Bool),
      r + 3 ≤ 2*s → r + 2*s ≤ R → 32*R ≤ a → 32*R ≤ c →
      j ≠ 0 → 16*(R:ℤ) ≤ (if side then m else -m) →
      ∀ (F : Observable) (hF : IsBoundedObservable F), DependsOn F (box r : Set Site) →
      ∀ (i : ℕ) (B : Finset UniqueCFT.Entropy.Sweep.Site) (X : Ultra.operators Wave.Layer) (K : ℝ),
        0 < K → rowOn W X i B → (∀ p, ‖X.val p‖ ≤ K) →
        (∀ x ∈ B, if side then m + 1 ≤ Equator.Plane.place x j else Equator.Plane.place x j ≤ m - 1) →
        ‖step hν ^ a * (Edge.rowWeak ν W i X * sandwich hν hF (2*s) (2*c))‖ ≤
            C * K * prediction (above F (2*s)) R ∧
        ‖sandwich hν hF (2*a) (2*s) * (Edge.rowWeak ν W i X * step hν ^ c)‖ ≤
            C * K * (prediction (below F (2*s) - above F (2*s)) R +
              prediction (above F (2*s)) R) := by
  obtain ⟨C,hC,h⟩ := genuine_exchange hν ht hW
  refine ⟨C,hC,?_⟩
  intro r R a s c j m side hs hR ha hc hj hm F hF hd i B X K hK hX hXK hB
  let G := Edge.rowWeak ν W i X
  have hbox (a' c' : ℕ) (ha' : 16*R ≤ a'+2*s) (hc' : 16*R ≤ c'+2*s) :=
    h r (2*s) R a' c' j m side hs hR (by omega) (by omega) ha' hc' hj hm F hF hd i B X K hK hX hXK hB
  constructor
  · have hh := (hbox (2*a-2*s) (2*c) (by omega) (by omega)).2
    rw [late,show 2*a-2*s+2*s = 2*a by omega,← step_pow] at hh
    exact hh
  · obtain ⟨he,hl⟩ := hbox (2*a) (2*c-2*s) (by omega) (by omega)
    have hn := (norm_sub_norm_le (early hν hF G (2*a) (2*s) (2*c-2*s))
      (late hν hF G (2*a) (2*s) (2*c-2*s))).trans he
    rw [early,show 2*c-2*s+2*s = 2*c by omega,← step_pow] at hn
    rw [mul_add]
    exact (sub_le_iff_le_add.mp hn).trans (add_le_add le_rfl hl)

end Rotation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert
end
