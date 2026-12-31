module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Vertical.Connection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Vertical.Interval
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast.Grid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Use the same functional for the contour, the two limiting
orders, and decay at infinity. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Vertical

open StatisticalMechanics Filter MeasureTheory NonGaussian Critical
open Planar.Stress.Fixed (Observable)
open Equator.Loop.Time.Light.Plane (Hilbert nested_le)
open Equator.Peak.Wall.Width (Reading)
open Axis.Purity.Insert (Grid Column)
open Selection.Network.Mobius (Table)
open Selection.Network.Eliminate.Origin.Cap.Traction
open Selection.Network.Eliminate.Origin.Cap.Traction.Remote (Samples pair)
open Selection.Threshold (Fiber)
open Thermal.Exclusion
open Thermal.Exclusion.Detection
open Thermal.Exclusion.Detection.Positive.Cross.Ratio (frame)
open Thermal.Exclusion.Detection.Positive.Disk (origin)
open Thermal.Exclusion.Detection.Positive.Disk.Cone (Realizes)
open Thermal.Exclusion.Detection.Positive.Disk.Slit (Lift)
open Thermal.Exclusion.Delete.Exterior (Motion)
open Thermal.Exclusion.Wall (vacuum)
open Thermal.Dose.Transport.Physical (Heats)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow)
open Forecast (ofGrid Planes)
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {t : ℕ → ℝ} (g : Grid hν U t)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {P : Fiber} [CompleteSpace P.E] {j : P.E →ₗᵢ[ℝ] Hilbert hν (nested_le U hW) g.tends}
    (hj : Axis.Purity.Realizes (Axis.Dilation.Reality.plane hν (nested_le U hW) g.tends) P j)
    {N r : ℕ → ℕ} {s c a b M : ℝ} {X : ℕ → Observable} {x w o : P.E}
    (K : Column g) (hN : Tendsto (fun i => (N i:ℝ)/Real.exp (t i)) U (𝓝 1))

local notation "H" => Hilbert hν (nested_le U hW) g.tends
local notation "C" => Axis.Purity.frame hν hW g.tends hj

variable {p : ℝ → Hilbert hν (nested_le U hW) g.tends →L[ℂ] Hilbert hν (nested_le U hW) g.tends}
    {J : Conjugation (Hilbert hν (nested_le U hW) g.tends)}
    {l : Flow (UniqueCFT.Geometry.Wedge.Motion (Hilbert hν (nested_le U hW) g.tends))}
    (hp : Planes (Axis.Purity.frame hν hW g.tends hj) N j p) (hh : Heats J l p)
    (hb : 0 < b) (hr : Tendsto (fun i => (r i:ℝ)/N i) U (𝓝 b))
    (hM : 0 < M) (hX : Mixing.Priced ↑U r X M)
    {G : Motion P} {T : P.E →L[ℝ] P.E}

local notation "E" => ofGrid g K hN hp hh hb hr hM hX

private theorem prescribed {q : ℕ → ℕ} {Y : ℕ → Wall.Observable}
    {Λ : Table →ₗ[ℝ] ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : Samples hν (g.mesh g.follows_cell hρ)
      (X * fun i σ => Positive.Disk.Slit.atTime (q i) (Y i) σ) U Λ) :
    Opening.Reads g q X Y Λ := by
  intro Z v ht
  have hn : ν.toMeasure = vacuum := by rw [free_unique hν Threshold.free_at_chi]
  refine h Z v (ht.congr fun i => ?_)
  unfold sampled
  rw [← hn]
  rfl

set_option maxHeartbeats 900000 in
theorem access (L : Lift (P := P) (frame C G a) N a T) (ha : 0 < a) (hs : 0 < s) (he : s = 3*c)
    (hb' : 32*b ≤ c) (ha' : 40*a < s/100)
    (ho : Realizes (frame C G a) (fun _ => origin) o)
    (hx : Reading C N j X c (j x)) (hw : Reading C N j X s (j w)) :
    ∃ Λ : Table →ₗ[ℝ] ℝ, Samples (E).free (E).mesh ((E).X * ((E).slitBox L ha hs).placed) U Λ ∧
      Flux.Decays (tensor K Λ) ∧ Session K hW s c (2*b) (4*a) Λ
        (j (G.L a (T o))) (j x) (j (G.L a o)) (j (G.L a (T.adjoint (G.L a⁻¹ w)))) := by
  have hd : 10*(2*(E).b+((E).slitBox L ha hs).size) < ‖((E).slitBox L ha hs).point‖ := by
    change 10*(2*b+4*a) < ‖s • (QFTInfra.CFT.axis 2 : QFTInfra.Foundation.Point 2)‖
    have ht := Cylinder.offset_le s 0
    rw [Pi.zero_apply,zero_sub,abs_neg,abs_of_pos hs,dist_zero_left] at ht
    linarith only [ht,he,hs,hb',ha']
  obtain ⟨Λ,h,hv,hf⟩ := pair E ((E).slitBox L ha hs) hd (show 0 < 4*a by positivity)
  refine ⟨Λ,h,hf,hs,he,by linarith,by linarith,hv,?_⟩
  have hm : Opening.Reads g ((E).cut s) X L.sample Λ :=
    by
      have hplace : ((E).slitBox L ha hs).placed =
          fun i σ => Positive.Disk.Slit.atTime ((E).cut s i) (L.sample i) σ :=
        funext fun i => funext fun σ => (E).slit_placed L ha hs i σ
      rw [hplace] at h
      exact prescribed g (X := X) (q := (E).cut s) (Y := L.sample)
        (by positivity : 0 ≤ 2*b) h
  exact connection g hW hj (G := G) (N := N) (T := T) L ha ((E).cut_scale hs) (by linarith) ho hm
    (Opening.incoming g hW hj hp.top (E).setup.scale hr hX (by linarith) hx)
    (Opening.incoming g hW hj hp.top (E).setup.scale hr hX (by linarith) hw)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Vertical
end
