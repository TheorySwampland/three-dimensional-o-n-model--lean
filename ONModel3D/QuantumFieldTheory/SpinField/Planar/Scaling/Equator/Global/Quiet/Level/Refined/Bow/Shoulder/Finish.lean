module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Shoulder.Face
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Clip.Drift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Test a shoulder in the original chart and then transfer
both faces to the physical sphere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Shoulder

open Metric Real Set Biarc
open Latitude (widths)
open Bow.Fan (Chart)
open Bow.Contact (constant)
open Terminal (face view profile Bend)
open Tip (bend)

def Pass (θ r l : ℝ) (p : ℂ) (f g : Frame) (a b : ℝ) (e : Bool) (Z : Set ℂ) :=
  ∀ x : ℂ, ‖scaled θ r x-scaled θ r p‖ < l →
    (0 < profile f g a b (scaled θ r x) → x ∈ face e Z Z) ∧
    (profile f g a b (scaled θ r x) < 0 → x ∉ face e Z Z)

def Model (θ d w l b : ℝ) (p : ℝ → ℂ) (Z : ℝ → Set ℂ)
    (s t : ℝ) (e : Bool) :=
  ∀ r ∈ widths, ∃ f g : Frame,
    let a := Terminal.sign e (bend (r+s))
    let c := Terminal.sign e (bend (r+t))
    f.base = scaled θ r (p r) ∧ Bend f g a c constant w ∧
      Pass θ r l (p r) f g a c e (Z r) ∧
      ∀ y : Space, ‖y‖ = 1 → ‖y-f.base‖ ≤ constant*w →
        |f.score c y - Terminal.sign e ((Tip.altitude d b y-cos r)/sin r)| ≤ 10*(constant*w)^2

variable {θ d u β w l b r : ℝ} {g : Chart} {X Y Z : ℝ → Set ℂ} {p : ℝ → ℂ}

theorem face_chart (ht : θ ∈ Latitude.belt) (hr : r ∈ widths) (A : Set ℂ) (e : Bool)
    (x : ℂ) :
    Level.orbit (θ,r) • x ∈ face e (view θ r A) (view θ r A) ↔ x ∈ face e A A := by
  cases e <;> simp only [face,Bool.false_eq_true,ite_false,ite_true,mem_compl_iff,Clip.from_view ht hr]

theorem Pin.finish (h : Pin θ d u β w l g X Y p b) (hz : Between X Y Z)
    {s t : ℝ} {e : Bool} (hs : |s| ≤ 1/100) (ht : |t| ≤ 1/100)
    (hm : Model θ d w l b p Z s t e) :
    Fan.Shoulder constant θ w l p Z g.disk := by
  refine ⟨s,t,e,hs,ht,?_⟩
  intro r hr
  obtain ⟨f,k,hf,hk,hp,he⟩ := hm r hr
  have ho := orbit_pos (z := (θ,r)) ⟨h.panel.scene.base,hr⟩
  have hw := h.panel.pos
  have hi (y : ℂ) : ∃ x : ℂ, Level.orbit (θ,r) • x = y :=
    ⟨(Level.orbit (θ,r))⁻¹ • y,smul_inv_smul₀ ho.ne' y⟩
  refine ⟨f,k,by rw [hf]; exact h.visible hr,?_,hk,?_,?_⟩
  · rw [hf,scaled,sub_self,norm_zero]
    unfold constant
    positivity
  · intro y hy _
    obtain ⟨x,rfl⟩ := hi y
    rw [hf] at hy
    rw [face_chart h.panel.scene.base hr]
    exact hp x hy
  intro y hy
  obtain ⟨x,rfl⟩ := hi y
  have hh := he _ (stereo_unit _) hy
  rw [hf] at hy
  simp only [mem_inter_iff,mem_union,face_chart h.panel.scene.base hr]
  exact h.central hr hz e hy hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Shoulder
end
