module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Pulse.Place
import Mathlib.Tactic.Ring

/-! A displacement of the marked point leaves all spectators unchanged in the chosen chart. The correlation identity holds as a germ at zero displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Pulse

open Critical QFTInfra.Foundation QFTInfra.CFT Filter
open Stress (Tensor magneticExtension)
open Stress.Geometry Stress.Insertion.Radial
open Stress.Insertion.Radial.Mirror (frame_injective size_frame)
open Stress.Visible.Spin (Family)
open Stress.WardFlux (radialFactor)
open Stress.WardFlux.Single (localCharge Captures bell interior_bell)
open Flux (exterior)
open Selection.Letter.Packet.Field.Radial (System)
open Selection.Network.Flow (Spectrum)
open Equator.Rigid (normalizedKernel)
open scoped Topology ContDiff RealInnerProductSpace

variable {Q : FieldLaw 2} {G : ScalarStressKernel 2 (Fin 2)} {Δ d : ℝ}
    {n k : ℕ} {m : Fin 2} {y : Config 2 (n+1)}
    {i : Fin (n+1)} {B : Tensor} {p : Point 2}
    {w : Space G Δ}
local notation "G₀" => magneticExtension (normalizedKernel Q)


def shift {n : ℕ} (y : Config 2 n) (i : Fin n) (p : Point 2) : Config 2 n :=
  y + Pi.single i p

theorem shift_zero {n : ℕ} (y : Config 2 n) (i : Fin n) : shift y i 0 = y := by
  simp [shift]

theorem shift_smooth {n : ℕ} (y : Config 2 n) (i : Fin n) : ContDiff ℝ ∞ (shift y i) := by
  refine contDiff_pi.mpr fun j => ?_
  by_cases h : j = i <;> simp only [shift,Pi.add_apply,Pi.single_apply,h,ite_true,ite_false]
  · exact contDiff_const.add contDiff_id
  exact contDiff_const

theorem shift_injective {n : ℕ} {y : Config 2 n} (hy : Function.Injective y) (i : Fin n) :
    ∀ᶠ p in 𝓝 (0:Point 2), Function.Injective (shift y i p) :=
  (shift_smooth y i).continuous.continuousAt.eventually
    ((Stress.Fixed.Construction.isOpen_injective_config n).mem_nhds
      (show Function.Injective (shift y i 0) by rw [shift_zero]; exact hy))

theorem Place.shifted (a : Place y i) (p : Point 2) :
    Flux.move a.scale (y i) ∘ shift y i p ∘ Equiv.swap 0 i =
      Fin.cons (a.scale • p) (inversion ∘ a.point) := by
  funext j
  cases j using Fin.cases with
  | zero => simp [shift,Flux.move]
  | succ j =>
    have hn : Equiv.swap 0 i j.succ ≠ i := by
      intro he
      exact Fin.succ_ne_zero j ((Equiv.swap 0 i).injective
        (he.trans (Equiv.swap_apply_left 0 i).symm))
    have he := congrFun a.moved j.succ
    simp only [Function.comp_apply,exterior,Fin.cons_succ] at he
    simp only [Function.comp_apply,shift,Pi.add_apply,Pi.single_eq_of_ne hn,add_zero,Fin.cons_succ]
    exact he

def value (G : ScalarStressKernel 2 (Fin 2)) (m : Fin 2) (n : ℕ) (y : Config 2 n) : ℂ :=
  spin G n (label m n) y

theorem value_smooth (hc : G.IsConformal (fun _ => Δ)) (m : Fin 2)
    {n : ℕ} {y : Config 2 n} (hy : Function.Injective y) : ContDiffAt ℝ ∞ (value G m n) y :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp y
    ((hc.smooth _ _).contDiffAt ((Stress.Fixed.Construction.isOpen_injective_config _).mem_nhds hy))

def exposed (G : ScalarStressKernel 2 (Fin 2)) (m : Fin 2) (z : Config 2 n) (p : Point 2) :=
  value G m (n+1) (Fin.cons p (inversion ∘ z))

theorem Place.germ (hc : G.IsConformal (fun _ => Δ)) (m : Fin 2)
    (hy : Function.Injective y) (a : Place y i) :
    (fun p => exposed G m a.point (a.scale • p)) =ᶠ[𝓝 0]
      fun p => ((a.scale^(-(((n+1:ℕ):ℝ)*Δ)):ℝ):ℂ) * value G m (n+1) (shift y i p) := by
  filter_upwards [shift_injective hy i] with p hp
  let u := shift y i p
  have he := dilate_spin hc (label m (n+1)) (hp.comp (Equiv.swap 0 i).injective)
    (-(a.scale • y i)) a.pos
  have hm : (fun j => a.scale • (1:Tensor).mulVec ((u ∘ Equiv.swap 0 i) j) +
      -(a.scale • y i)) = Fin.cons (a.scale • p) (inversion ∘ a.point) := by
    rw [← a.shifted]
    funext j
    simp only [Flux.move,Function.comp_apply,Matrix.one_mulVec,u,sub_eq_add_neg,smul_add,smul_neg]
  rw [exposed,value,value,← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  rw [hm,neg_mul] at he
  refine he.trans (congrArg (a.scale^(-(((n+1:ℕ):ℝ)*Δ)) * ·) ?_)
  exact reindex hc (label m (n+1)) hp (Equiv.swap 0 i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Pulse
end
