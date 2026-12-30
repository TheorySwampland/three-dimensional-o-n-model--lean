module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Collar.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Slit.Profile
import Mathlib.Tactic.Positivity

/-! The same local radius and the same covering can be used on
the five near records. Consequently the screening constant is
independent of the number of spatial scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Collar

open Finset Real Filter StatisticalMechanics UniqueCFT.Entropy
open Equator.Plane (layer place)
open Equator.Prior (flat)
open Equator.Prior.Volume (mem_layer)
open Slit (Profile mesh Fits Levels)
open Success (Gate Space reading part vacuum)
open scoped Classical

variable {n d l w : ℕ} {P Z Q : Finset Sweep.Site} {a : Site → ℝ}

def fan (n : ℕ) (P : Finset Sweep.Site) (a : Site → ℝ) :=
  (box n).filter fun x => close P a 10 x

def size (d : ℕ) := d*(2*d+3)^3

structure Zone (n d l w : ℕ) (P : Finset Sweep.Site) (a : Site → ℝ) : Prop where
  slow : Slow a
  pos : 0 < w
  lower : ∀ x ∈ fan n P a, 128*(w:ℝ) ≤ a x
  upper : ∀ x ∈ fan n P a, a x < 128*(mesh w l:ℝ)
  room : ∀ x ∈ fan n P a, ∀ y, dist y x ≤ a x → y ∈ box n
  cover : ∀ i < l, Fits d (mesh w i)
    ((fan n P a).filter fun x => a x < 128*(mesh w (i+1):ℝ))

namespace Zone

theorem profile {X T : Finset Site} (hx : X ⊆ fan n P a)
    (hg : ∀ x ∈ X, ∀ y ∈ T, a x ≤ 16*dist x y) (h : Zone n d l w P a) :
    Profile n d l w X T a := by
  refine ⟨h.pos,fun x hi => h.lower x (hx hi),fun x hi => h.upper x (hx hi),
    fun x _ y _ => (h.slow y x).trans_eq (by rw [dist_comm]),fun x hi => h.room x (hx hi),hg,
    fun i hi => ?_⟩
  obtain ⟨R,hR,hr⟩ := h.cover i hi
  exact ⟨R,hR,fun x he => hr x
    (mem_filter.mpr ⟨hx (mem_filter.mp he).1,(mem_filter.mp he).2⟩)⟩

variable (f : Frame n Z P Q a)

private theorem contains {X : Finset Sweep.Site} (hx : X ⊆ layer n)
    (hh : ∀ i ∈ X, close P a 10 (place i)) : flat X ⊆ fan n P a := by
  intro x h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  have he : place i ∈ flat (layer n) := mem_image_of_mem _ (hx hi)
  exact mem_filter.mpr ⟨(mem_layer.mp he).1,hh _ hi⟩

private theorem basis (h : Zone n d l w P a) {A B : Finset Sweep.Site} {r : ℝ}
    (hp : P.Nonempty) (ha : A ⊆ layer n) (hb : Band P A B a r) (hr : r ≤ 6) :
    Nonempty (Success.Shell n (size d) l A B (shell hp a n r)) := by
  have hu : flat A ⊆ fan n P a := contains ha fun i hi =>
    close_mono hb.width (hr.trans (by norm_num)) (hb.near i hi)
  have hv : shell hp a n r ⊆ fan n P a := by
    intro x hx
    exact mem_filter.mpr ⟨(mem_shell.mp hx).1,hb.shell_inside hr hx⟩
  exact ⟨⟨(h.profile hu (hb.plane_gap h.slow hr)).levels,
    (h.profile hv (hb.shell_gap h.slow hr)).levels,covered hp a n r⟩⟩

theorem plan (h : Zone n d l w P a) : Nonempty (f.gate.Plan (size d) l) := by
  have hc : flat f.gate.C ⊆ fan n P a := by
    apply contains f.gate.collar
    intro i hi
    change i ∈ band n Z P a 4 \ P at hi
    have hh := (mem_filter.mp (mem_sdiff.mp hi).1).2
    exact close_mono f.wide (by norm_num : (4:ℝ) ≤ 10) hh
  obtain ⟨h₁⟩ := h.basis f.nonempty f.gate.first f.inner (by norm_num)
  obtain ⟨h₂⟩ := h.basis f.nonempty f.gate.body f.outer (by norm_num)
  exact ⟨⟨(h.profile hc (f.cost_gap h.slow)).levels,h₁,h₂⟩⟩

end Zone

theorem screen (d : ℕ) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ {n l w : ℕ} {Z P Q : Finset Sweep.Site} {a : Site → ℝ}
      (f : Frame n Z P Q a), Zone n d l w P a → ∀ t L : ℝ, 1 ≤ t → D*(1+(l:ℝ))+L ≤ t^2 →
      ∀ᶠ k : ℕ in atTop, ∀ Y : Space n k →L[ℂ] Space n k, ‖Y‖ ≤ 1 →
        Y ∈ (part k f.gate.room).commutant →
        reading f.gate.base f.gate.first f.gate.last (Y (vacuum n k)) ≤
          C * (t^3 * ‖Y (vacuum n k)‖^2 + exp (-L)) := by
  obtain ⟨A,D,ha,hD,h⟩ := Gate.uniform (size d)
  refine ⟨Gate.price A,D*(1+(size d:ℝ)),by unfold Gate.price; positivity,by positivity,?_⟩
  intro n l w Z P Q a f hz t L ht hL
  obtain ⟨r⟩ := hz.plan f
  exact (h r).screen (by positivity) ht (by
    linarith only [hL,mul_nonneg hD.le (Nat.cast_nonneg (α := ℝ) l),
      mul_nonneg hD.le (Nat.cast_nonneg (α := ℝ) (size d))])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Collar
end
