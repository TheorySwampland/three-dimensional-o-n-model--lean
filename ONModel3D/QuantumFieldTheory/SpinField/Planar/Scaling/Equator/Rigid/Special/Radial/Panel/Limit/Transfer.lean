module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Panel.Limit.Scalar
import Mathlib.Tactic.Linarith

/-! Remove both heat factors while allowing a varying transverse
point. The residual positive heat on the incoming vector is
handled by the uniform preheated limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Panel

open QFTInfra.Foundation NonGaussian Critical MeasureTheory Filter
open Equator.Loop.Time.Light.Plane (origin Hilbert nested_le)
open Axis.Purity.Insert (Grid Column germ germ_real)
open Axis.Purity.Insert.Rotation (sign π cellValue)
open Planar.Recovery.Plane.Cone.Physical (translation)
open Cylinder (point)
open scoped Topology InnerProductSpace ComplexConjugate

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {u : Ultrafilter ℕ} {t : ℕ → ℝ} {g : Grid hν u t}
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (K : Column g) {V : Point 2 → Point 2} {s b τ : ℝ}

local notation "H" => Hilbert hν (nested_le u hW) g.tends
local notation "Ω" => origin hν (nested_le u hW) g.tends
local notation "R" => travel (translation hν hW g.tends)
local notation "U₀" => time R
local notation "κ" => (fun a : ℝ =>
  Equator.Loop.Time.Light.Plane.time hν (nested_le u hW) g.tends ((a:ℂ)*Complex.I))
local notation "P₀" => germ hW K


namespace Limit

variable {l : Filter (ℝ × ℂ)} {z : ℂ}
    (ht : Tendsto Prod.fst l (𝓝[>] (0:ℝ))) (hz : Tendsto Prod.snd l (𝓝 z))

theorem continuous_trace {w x : H} (hw : w ∈ orbit U₀) (hx : x ∈ orbit U₀) (j : Fin 3) :
    Continuous (Trace.trace P₀ w x j) :=
  (Trace.continuous_boundary P₀ (travel_shift (translation hν hW g.tends))
    (plane_commute hν hW g.tends) (plane_clock hν hW g.tends)
    (plane_symm hν hW g.tends) hw hx j).comp (continuous_const.prodMk continuous_id)

theorem reverse {w x : H} (hw : w ∈ orbit U₀) (hx : x ∈ orbit U₀) (j : Fin 3) (y : ℂ) :
    conj (Trace.trace P₀ w x j y) = Trace.trace P₀ x w j y := by
  have h (v u : H) (hv : v ∈ orbit U₀) (hu : u ∈ orbit U₀) :=
    (Trace.uniform P₀ (travel_shift (translation hν hW g.tends))
      (plane_commute hν hW g.tends) (plane_clock hν hW g.tends)
      (plane_symm hν hW g.tends) hv hu j).tendsto_at (0,y)
  refine tendsto_nhds_unique_of_eventuallyEq
    ((Complex.continuous_conj.tendsto _).comp (h w x hw hx)) (h x w hx hw) ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  change conj (Trace.matrix P₀ w x j a (0,y)) = Trace.matrix P₀ x w j a (0,y)
  rw [shifted,shifted,inner_conj_symm,germ_real hW K j a a ha ha]

include ht hz

private theorem uniform {F : ℝ → ℂ → ℂ} {f : ℂ → ℂ} (hf : Continuous f)
    (h : TendstoUniformly F f (𝓝[>] 0)) :
    Tendsto (fun p => F p.1 p.2) l (𝓝 (f z)) := by
  have hu : TendstoUniformly (fun p => F p.1) f l := fun _ hε => ht.eventually (h _ hε)
  exact hu.tendsto_comp hf.continuousAt hz

theorem lower {w : H} (hw : w ∈ orbit U₀) (hd : 0 < s-b) (j : Fin 3) (x : H) :
    Tendsto (fun p => conj (Opening.element hW K 2 j (point (s-p.1) p.2) p.1 (s-p.1-b) w x))
      l (𝓝 (-multiplier j * Trace.trace P₀ (κ (s-b) x) w (π j) z)) := by
  have hx := (plane_clock hν hW g.tends).regular _ hd x
  have h := Trace.approach P₀ (travel_shift (translation hν hW g.tends))
    (plane_commute hν hW g.tends) (plane_clock hν hW g.tends)
    (plane_symm hν hW g.tends) hw (π j) hd x
  have hl := uniform ht hz (continuous_trace hW K hw hx (π j)) h
  rw [← reverse hW K hw hx]
  refine (((Complex.continuous_conj.tendsto _).comp hl).const_mul _).congr' ?_
  filter_upwards [ht.eventually (Ioo_mem_nhdsGT (half_pos hd))] with p hp
  exact (incoming hW K j hp.1 (by linarith only [hp.2]) p.2 w x).symm

theorem upper {x : H} (hx : x ∈ orbit U₀) (hb : 0 < b) (j : Fin 3) (s : ℝ) :
    Tendsto (fun p => conj (Opening.element hW K 2 j (point (s+p.1) p.2) b p.1 Ω x))
      l (𝓝 (-multiplier j * Trace.trace P₀ x Ω (π j) z)) := by
  have ho : Ω ∈ orbit U₀ := fixed_orbit fun t => Inversion.stationary (g := g) hW (t,0)
  have h := (Trace.uniform P₀ (travel_shift (translation hν hW g.tends))
    (plane_commute hν hW g.tends) (plane_clock hν hW g.tends)
    (plane_symm hν hW g.tends) ho hx (π j)).comp (fun y => (0,y))
  have hl := uniform ht hz (continuous_trace hW K ho hx (π j)) h
  rw [← reverse hW K ho hx]
  refine (((Complex.continuous_conj.tendsto _).comp hl).const_mul _).congr' ?_
  filter_upwards [ht.eventually (Ioo_mem_nhdsGT hb)] with p hp
  exact (outgoing hW K j hp.1 hp.2 s p.2 x).symm

end Limit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Panel
end
