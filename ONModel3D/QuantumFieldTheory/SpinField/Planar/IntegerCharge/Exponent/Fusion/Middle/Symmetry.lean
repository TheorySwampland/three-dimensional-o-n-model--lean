module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Middle.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Middle.Family
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Middle.First
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Middle.Inside
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Middle.Last
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Middle.Limit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Middle.Outside
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Middle.Report
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Middle.Room

/-! The two orders of scale limits each give a symmetric kernel.
Resolving both endpoints first also retains the unit-scale test
in the same positive kernel as the two moving labels. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Middle

open Scaling Scaling.Collision
open Estimate (Pair)
open Window (Bounded)
open Weak (End Safe first)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ α H M : ℝ}
    {P Q : Pair} {G : Table H}

private theorem mixed (h : Quad.Data ν S z μ Δ α) (hg : Family ν z μ Δ α H M P Q G)
    (C D : End) (hP : Safe P) (hQ : Safe Q) :
    ∃ K : Label H → Label H → ℝ, Bounded (charge μ Δ H M) K ∧
      (∀ A B : End, ∀ {X Y : Pair}, Safe X → Safe Y →
        Report K (some A) (some B) X Y (block (first ν z α) C D A B P X Y Q)) ∧
      (∀ B : End, ∀ {T Y : Pair}, Safe T → Safe Y →
        Report K none (some B) T Y (test (first ν z α) C D B P T Y Q)) := by
  obtain ⟨K,hk,ht⟩ := last_kernel hg C D
  refine ⟨K,hk,?_,?_⟩
  · intro A B X Y hX hY
    have := outside_ne C D (some A) (some B)
    exact limit h hg (outside_ratios C D A B) hP hX hY hQ (ht (some A) (some B))
  · intro B T Y hT hY
    have := outside_ne C D none (some B)
    exact limit h hg (test_ratios C D B) hP hT hY hQ (ht none (some B))

theorem symmetry (h : Quad.Data ν S z μ Δ α) : Symmetry (first ν z α) where
  cycle Z A B D P X Y Q hP hX hY hQ := by
    obtain ⟨H,hH,hp,hq,hx,hy,_⟩ := room hP hX hY hQ hX
    obtain ⟨M,G,hg⟩ := acquire h hH hp hq
    obtain ⟨K,hk,ht⟩ := first_kernel hg Z D
    have hc (I J : End) {U V : Pair} (hu : Safe U) (hv : Safe V) :
        Report K (some I) (some J) U V (chain (first ν z α) Z I J D P U V Q) := by
      have := inside_ne Z I J D
      exact limit h hg (inside_ratios Z I J D) hP hu hv hQ (ht I J)
    exact Report.symm hk hx hy (hc A B hX hY) (hc B A hY hX)
  swap C D A B P X Y Q hP hX hY hQ := by
    obtain ⟨H,hH,hp,hq,hx,hy,_⟩ := room hP hX hY hQ hX
    obtain ⟨M,G,hg⟩ := acquire h hH hp hq
    obtain ⟨K,hk,hb,_⟩ := mixed h hg C D hP hQ
    exact Report.symm hk hx hy (hb A B hX hY) (hb B A hY hX)
  flat C D A B P X Y Q T hP hX hY hQ hT he := by
    obtain ⟨H,hH,hp,hq,hx,hy,ht⟩ := room hP hX hY hQ hT
    obtain ⟨M,G,hg⟩ := acquire h hH hp hq
    obtain ⟨K,hk,hb,hs⟩ := mixed h hg C D hP hQ
    exact Report.project hk hx hy ht (hb A A hX hX) (hb B B hY hY) (hb A B hX hY)
      (hs A hT hX) (hs B hT hY) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Middle
