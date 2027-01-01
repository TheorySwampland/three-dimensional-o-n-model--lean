module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Flux.Smooth
import Mathlib.Tactic.Module

/-! A spin slice carries two symmetric free indices. It need not transform as a stress tensor. Its columns still obey all separated divergence equations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Flux

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory
open Stress (magneticExtension Tensor wardPartial wardPartial_apply)
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Mirror (has_scale flow_outer polarize polarize_single)
open Stress.Multiple.Expansion (outerState)
open Stress.Visible.Spin (Family)
open Stress.WardFlux
open scoped Topology ContDiff RealInnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ d r t s : ℝ} {n : ℕ}
    {x : Point 2} {y : Config 2 n} {v : Space G Δ} {V : Family (Space G Δ)}
    {a b i j : Fin 3}
variable (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)


structure Slice (G : ScalarStressKernel 2 (Fin 2)) (Δ d : ℝ) (V : Family (Space G Δ)) : Prop where
  mode : ∀ a b, Eigen G Δ d (V a b)
  symmetric : ∀ a b, V a b = V b a
  trace : ∑ a, V a a = 0
  lowering : ∀ b (f : Raw), (∑ a, ⟪V a b,K₀ G Δ a f⟫) = 0

variable {u : Primary G Δ (s+1)}
local notation "A" => angles hc hb (s+1)

theorem of_panel (hs : (A).C u = (s*(s+1)) • u) (hz : (A).Z u = 0) :
    Slice G Δ (s+1) (fun i j => (panel A s u i j).val) := by
  refine ⟨fun i j => (panel A s u i j).property.1,fun i j =>
    congrArg Subtype.val (panel_symmetric A i j),?_,Conserved.divergence hc hb hs hz⟩
  have h : (∑ i, panel A s u i i) = 0 := by
    rw [Fin.sum_univ_three]
    change (s*(s-1)) • u + ((A).X ((A).X u) + s • u) + ((A).Y ((A).Y u) + s • u) = 0
    rw [show (A).Y ((A).Y u) = -(s*(s+1)) • u - (A).X ((A).X u) from
      eq_sub_of_add_eq' (panel_sum A hs hz)]
    module
  simpa only [Submodule.coe_sum,Submodule.coe_zero] using congrArg Subtype.val h

variable (h : Slice G Δ d V)
include h

theorem Slice.divergence (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (l : Fin n → Fin 2) (hd : Function.Injective (Fin.cons x y)) (b : Fin 3) :
    (∑ a, fderiv ℝ (fun z => read G Δ d l z y (V a b)) x (axis a)) = 0 := by
  obtain ⟨r,hr,he⟩ := has_scale hd
  have hm := magnify_injective (p := (x,y)) hr (Fin.cons_injective_iff.mp hd).2
  have hv := h.lowering b (raw (external l hm he))
  simp only [K₀,lin_raw,Word.K,external] at hv
  have hd' (a) := derivative hc hb (h.mode a b) l hd hr he a
  simp only [hd',← Finset.mul_sum,hv,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Flux
end
