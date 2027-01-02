module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Ray.Symbol
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Ray.Angular
import Mathlib.Tactic.Ring

/-! The two real components of the magnetic derivative have highest frequency equal to its order. -/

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
open Grade (level action)
open Frequency (TopPair)
variable {r s : Space G Δ}
variable {hc}

theorem Symbol.rotate (h : Symbol hc m k r s) (w : Space G Δ) (t : ℝ) :
    read r s (Stress.Insertion.Radial.turn G Δ 0 1 t w) = phase t ^ k * read r s w := by
  let f (p : Point 2) : ℂ := ⟪magneticState hc m p,w⟫
  have hs : ContDiffAt ℝ ∞ f 0 := smooth_inner (magneticState_smooth hc m (by simp [radius])) w
  have hl : ContDiffAt ℝ ∞ f (rotation (-t) 0) := by rwa [map_zero]
  have he : (fun p => (⟪magneticState hc m p,Stress.Insertion.Radial.turn G Δ 0 1 t w⟫:ℂ)) =ᶠ[𝓝 0]
      fun p => f (rotation (-t) p) := by
    filter_upwards [continuous_radius.continuousAt.eventually_lt_const
      (by simp [radius] : radius (0:Point 2) < 1)] with p hp
    have ht := turn_adjoint hc (by decide : (0:Fin 3) ≠ 1) (-t) (magneticState hc m p) w
    rw [rotate_center hc m _ hp,neg_neg] at ht
    exact congrArg Complex.ofReal ht.symm
  rw [h,h,(congr_jet _ _ _ he).eq_of_nhds,(rotate_up (-t)).linear k hl,
    neg_neg,map_zero]

theorem symbols (m : Fin 2) (k : ℕ) (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ) :
    ∃ u v : level G Δ (Δ+k), Symbol hc m k u.val v.val ∧
      TopPair (action hc hb (Δ+k)) k u v := by
  obtain ⟨r,s,h⟩ := exists_symbol hc m k
  obtain ⟨hr,hs⟩ := h.energy hb
  exact ⟨⟨r,hr⟩,⟨s,hs⟩,h,angular_of_rotate hc hb h.rotate⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Ray
end
