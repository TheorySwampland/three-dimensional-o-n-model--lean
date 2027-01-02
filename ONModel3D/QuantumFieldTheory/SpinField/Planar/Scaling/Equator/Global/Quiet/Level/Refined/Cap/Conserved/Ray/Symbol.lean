module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Ray.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Ray.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Eigen
import Mathlib.Tactic.Ring

/-! Form the exact complex magnetic derivative at the center as two real states and compute their common radial energy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Ray

open Critical QFTInfra.Foundation QFTInfra.CFT Filter
open Stress.Geometry
open Stress.Insertion.Radial
open Complex (I)
open scoped Topology ContDiff RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → ℂ} {x a b : E} {k : ℕ} {c : ℂ}
variable {G : ScalarStressKernel 2 (Fin 2)} {Δ d : ℝ} {m i : Fin 2} {n : ℕ}
    {p : Point 2} {z : Config 2 n}
variable (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)

open Stress.WardFlux (magneticState magneticState_smooth)

def Symbol (m : Fin 2) (k : ℕ) (r s : Space G Δ) : Prop :=
  ∀ w : Space G Δ, read r s w =
    jet (axis 0) (axis 1) k (fun p => (⟪magneticState hc m p,w⟫:ℂ)) 0

theorem exists_symbol (m : Fin 2) (k : ℕ) : ∃ r s, Symbol hc m k r s :=
  represent (axis 0) (axis 1) k
    (magneticState_smooth hc m (by simp [radius] : radius (0:Point 2) < 1))

variable {r s : Space G Δ}
variable {hc}

include hb in
theorem Symbol.scale (h : Symbol hc m k r s)
    (w : Space G Δ) {t : ℝ} (ht : UnitRadius t) :
    read r s (flow G Δ t w) = ((t^(Δ+k):ℝ):ℂ) * read r s w := by
  let f (p : Point 2) : ℂ := ⟪magneticState hc m p,w⟫
  have hs : ContDiffAt ℝ ∞ f 0 := smooth_inner (magneticState_smooth hc m (by simp [radius])) w
  let L := t • ContinuousLinearMap.id ℝ (Point 2)
  have hl : ContDiffAt ℝ ∞ f (L 0) := by rwa [map_zero]
  have he : (fun p => (⟪magneticState hc m p,flow G Δ t w⟫:ℂ)) =ᶠ[𝓝 0]
      fun p => ((t^Δ:ℝ):ℂ) * f (L p) := by
    filter_upwards [continuous_radius.continuousAt.eventually_lt_const
      (by simp [radius] : radius (0:Point 2) < 1)] with p hp
    rw [← flow_symm hc hb ht,scale_center hc hb m ht hp,real_inner_smul_left,
      Complex.ofReal_mul]
    rfl
  have hm := (scale_change (axis (d:=2) 0) (axis 1) t).linear k (x := 0) hl
  rw [map_zero] at hm
  rw [h,h,(congr_jet _ _ _ he).eq_of_nhds,constant_mul _ _ _ _ (f := fun z => f (L z))
    (hl.comp 0 L.contDiff.contDiffAt)]
  rw [show jet (axis 0) (axis 1) k (fun z => f (L z)) 0 = _ from hm,Real.rpow_add ht.1,Real.rpow_natCast,
    Complex.ofReal_mul,Complex.ofReal_pow,mul_assoc]

include hb in
theorem Symbol.energy (h : Symbol hc m k r s) :
    Eigen G Δ (Δ+k) r ∧ Eigen G Δ (Δ+k) s := by
  constructor
  · intro t ht
    apply inner_vector_ext
    intro a
    have h₁ := congrArg Complex.re (h.scale hb (vector G Δ a) ht)
    simpa [read_re,read_im,real_inner_smul_left,← flow_symm hc hb ht] using h₁
  intro t ht
  apply inner_vector_ext
  intro a
  have h₁ := congrArg Complex.im (h.scale hb (vector G Δ a) ht)
  simpa [read_re,read_im,real_inner_smul_left,← flow_symm hc hb ht] using h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Ray
end
