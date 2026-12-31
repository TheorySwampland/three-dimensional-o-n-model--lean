module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Vertical.Slab
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Slit.Charge
import Mathlib.Tactic.Linarith

/-! The input forecasts at two heights and the two actions of a
single calibrated slit give both orders for the same reading. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial

open Filter MeasureTheory StatisticalMechanics NonGaussian Critical Metric
open Planar.Stress.Fixed (Observable IsBoundedObservable)
open Planar.Stress.Fixed.Construction.Displacement (coord_le)
open Equator.Loop.Time.Light.Plane (Hilbert nested_le)
open Equator.Peak.Wall.Width (Reading)
open Axis.Purity.Insert (Grid Location)
open Selection.Network.Mobius (Table)
open Selection.Threshold (Fiber)
open Stiffness.Markov (lower upper)
open Thermal.Exclusion
open Thermal.Exclusion.Detection
open Thermal.Exclusion.Detection.Positive.Cross (Frame)
open Thermal.Exclusion.Detection.Positive.Cross.Plane (State embed)
open Thermal.Exclusion.Detection.Positive.Cross.Ratio (frame)
open Thermal.Exclusion.Detection.Positive.Disk (project0 origin extension)
open Thermal.Exclusion.Detection.Positive.Disk.Cone (Realizes)
open Thermal.Exclusion.Detection.Positive.Disk.Slit (Lift scaled unscaled read_after)
open Thermal.Exclusion.Delete.Exterior (Motion time_order)
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {t : ℕ → ℝ} (g : Grid hν U t)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {N r q : ℕ → ℕ} {s c a b M : ℝ} {Λ : Table →ₗ[ℝ] ℝ} {X : ℕ → Observable}
    {P : Fiber} {j : P.E → Hilbert hν (nested_le U hW) g.tends}
    (hj : Axis.Purity.Realizes (Axis.Dilation.Reality.plane hν (nested_le U hW) g.tends) P j)
    {x w o : P.E}

local notation "C" => Axis.Purity.frame hν hW g.tends hj

namespace Opening

theorem incoming (hn : Tendsto N U atTop)
    (hN : Tendsto (fun i => (g.a i).val * N i) U (𝓝 1))
    (hr : Tendsto (fun i => (r i:ℝ)/N i) U (𝓝 b)) (hx : Mixing.Priced ↑U r X M)
    (hc : b < c) (hy : Reading C N j X c (j x)) : Incoming g C X c x := by
  intro p hp
  have hp' := hp.ratio hN
  obtain ⟨z,hz,hy⟩ := hy
  have hi : Function.Injective j := by
    intro u v he
    have he' : j (u + (-1:ℝ) • v) = 0 := by
      rw [hj.add,hj.smul,he,Complex.ofReal_neg,Complex.ofReal_one,neg_one_smul,add_neg_cancel]
    have hm := hj.norm (u + (-1:ℝ) • v)
    rw [he',norm_zero,neg_one_smul,← sub_eq_add_neg] at hm
    exact sub_eq_zero.mp (norm_eq_zero.mp hm.symm)
  have : z = x := hi hz
  subst z
  refine ⟨?_,hy p hp'⟩
  filter_upwards [hx,(time_order hn hr hp' hc).1] with i hi hp
  exact ⟨hi.1,hi.2.1.mono fun _ hy => ((coord_le hy 2).2).trans (Int.ofNat_le.mpr hp.le)⟩

end Opening

namespace Vertical

variable [CompleteSpace P.E] {G : Motion P} {T : P.E →L[ℝ] P.E}

private theorem action (L : Lift (P := P) (frame C G a) N a T) (ha : 0 < a) {v : ℕ → State}
    (hv : Realizes C v w) :
    ∃ B : ℕ → State →L[ℝ] State,
      (∀ᶠ i in U, ∀ F : Wall.Observable, DependsOn F (upper 2 1) →
        project0 (L.sample i * F) = B i (project0 F)) ∧
      Realizes C (fun i => (B i).adjoint (v i)) (G.L a (T.adjoint (G.L a⁻¹ w))) := by
  have hv' : Realizes (frame C G a) v (G.L a⁻¹ w) :=
    Positive.Disk.Slit.unscaled (G := G) ha hv
  refine Exists.intro _ (And.intro ?_ (Positive.Disk.Slit.scaled (P := P) ha
    ((Lift.acts (P := P) (A := frame C G a) L).back v (G.L a⁻¹ w) hv')))
  filter_upwards [L.good] with i hi F hf
  exact read_after (L.width i) hi.1 hi.2.1 hf

set_option maxHeartbeats 900000 in
theorem connection (L : Lift (P := P) (frame C G a) N a T) (ha : 0 < a) (hq : Opening.At g q s) (hc : 0 < c)
    (ho : Realizes (frame C G a) (fun _ => origin) o)
    (h : Opening.Reads g q X L.sample Λ)
    (hx : Opening.Incoming g C X c x) (hw : Opening.Incoming g C X s w) :
    Slab g hW s c Λ (j (G.L a (T o))) (j x) (j (G.L a o))
      (j (G.L a (T.adjoint (G.L a⁻¹ w)))) := by
  constructor
  · intro y hy hs
    exact Opening.early g hW hj h hq hc hx L.upper (Positive.Disk.Slit.scaled ha (L.zero ho)) hy hs
  intro y hy
  obtain ⟨hX,hb⟩ := hw q hq
  have hv : Realizes C (fun i => Screen.state (q i) (X i)) w := by
    simpa only [Positive.Disk.Cone.Realizes,Screen.state_eq] using hb
  obtain ⟨B,hB,hl⟩ := action g hW hj L ha hv
  exact Opening.late g hW hj h hq hX L.upper (Positive.Disk.Slit.scaled ha ho) hB hl hy

end Vertical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial
end
