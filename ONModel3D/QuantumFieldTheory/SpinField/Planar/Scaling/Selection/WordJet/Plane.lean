module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Plane.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Plane.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Plane.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Moving
import Mathlib.Tactic.Linarith

/-! A change of actual base for magnetic words in any target direction.
The source is supplied on scalar rays only. Its input, history and
terminal readings all use the same plane and the same total-degree
grading, before choosing the source cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Plane

open Asymptotics Finset Filter PowerSeries Real
open Meet.Sparse

variable {ι J K : Type*} {l : Filter ι} {a F : ι → ℝ} {H : ι → History}
    {z : ∀ s, Trace (H s)} {v : ∀ s, Fixed.Axis (turn (H s))}
    {B k D : ℕ} {d : ℕ → J → ι → ℝ} {r : ℕ → K → ι → ℝ}
    {t : ι → Change} {f : ∀ s, Panel (t s)} {U V L c θ : ℝ} {Z W : ι → ℝ}

theorem Inputs.joint (h : Inputs l a H z v B k d r) (ha : Meet.PositiveScale l a)
    (hs : ∀ A : ℕ, ∀ᶠ s in l, (H s).Screen (a s ^ (1-1/4:ℝ)) (a s^A))
    (hf : ∀ A : ℕ, ∀ᶠ s in l, (H s).Shield (a s ^ A))
    (hc : Cells l a t f) (hl : ∀ᶠ s in l, ((t s).legs.card : ℝ) ≤ L * Meet.window a s)
    (hu : 1 ≤ U)
    (hZ : ∀ᶠ s in l, Meet.Marker.Restored (t s).origin (Z s) (Meet.depth a D s) U V θ)
    (hW : ∀ᶠ s in l, Meet.Marker.Restored (t s).origin.actual (W s) (Meet.depth a D s) U V θ)
    (hg : 0 ≤ c) (hm : ∀ᶠ s in l, 0 ≤ F s ∧ 1+F s ≤ Real.exp (c * Meet.depth a D s))
    (ho : ∀ᶠ s in l, Change.Reading ((z s).path (v s) (a s)) (t s) (F s)) :
    Change.Joint l a H (fun s => (z s).path (v s) (a s)) t k B D L (2*U) c F := by
  refine ⟨h.reports ha, (h.source 0).2.mass.mono fun _ h => h.2,
    Meet.Sparse.precise ha (h.source 0).2.length hs hf, hl,
    by linarith only [hu], ?_, hc.single ha k, hg, hm, ho⟩
  filter_upwards [hc.fits, hZ, hW] with s hs h₁ h₂
  exact hs.second hu h₁ h₂ k

/-- Endpoint formula at a common depth. The source coefficient
identification is required at each fixed scalar ray separately and only
at the indicated degree. The displacement may vanish. -/
theorem Inputs.directional {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : Inputs l a H z v B k d r) (ha : Meet.PositiveScale l a)
    (hs : ∀ A : ℕ, ∀ᶠ s in l, (H s).Screen (a s ^ (1-1/4:ℝ)) (a s^A))
    (hf : ∀ A : ℕ, ∀ᶠ s in l, (H s).Shield (a s ^ A))
    (hc : Cells l a t f) (hl : ∀ᶠ s in l, ((t s).legs.card : ℝ) ≤ L * Meet.window a s)
    (hu : 1 ≤ U)
    (hZ : ∀ᶠ s in l, Meet.Marker.Restored (t s).origin (Z s) (Meet.depth a D s) U V θ)
    (hW : ∀ᶠ s in l, Meet.Marker.Restored (t s).origin.actual (W s) (Meet.depth a D s) U V θ)
    (hg : 0 ≤ c) (hm : ∀ᶠ s in l, 0 ≤ F s ∧ 1+F s ≤ Real.exp (c * Meet.depth a D s))
    (ho : ∀ᶠ s in l, Change.Reading ((z s).path (v s) (a s)) (t s) (F s))
    (p q : ι → FormalMultilinearSeries ℝ E ℝ) (x y : ι → E)
    (hp : ∀ j r : ℕ, ∀ᶠ s in l, ∑ w ∈ (t s).atoms, (t s).q w *
      coeff j (sample (r:ℝ) (f s w none 1) *
        ∏ i ∈ (t s).legs, sample (r:ℝ) (f s w (some i) 2)) =
          p s j (fun _ => (a s)⁻¹ • x s + (r:ℝ) • y s))
    (hq : ∀ᶠ s in l, (t s).actual k = q s k (fun _ => y s)) (R : ℕ) :
    ∀ᶠ m in atTop, (fun s => q s k (fun _ => y s) -
      ((p s).changeOriginSeries k).partialSum (m+1-k) (x s) (fun _ => y s))
      =O[l] fun s => a s ^ R := by
  have hw := (h.joint ha hs hf hc hl hu hZ hW hg hm ho).window ha
  have he (j : ℕ) : ∀ᶠ s in l,
      coeff j (t s).atSource = coeff j (along (p s) (x s) (y s)) := by
    filter_upwards [ha.pos, hc.fits, (eventually_all_finset (range (j+1))).mpr
      fun r _ => hp j r] with s hs hfit he
    have ht := identify (p := p s) (x := (a s)⁻¹ • x s) (y := y s) hfit hs j he
    rwa [smul_inv_smul₀ hs.ne'] at ht
  filter_upwards [hw.directional ha p x y he R] with m hm
  refine hm.congr' ?_ EventuallyEq.rfl
  filter_upwards [hq] with s hq
  rw [← Change.actual_eq, hq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Plane
