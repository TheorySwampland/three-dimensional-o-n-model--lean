module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Inversion.Plate.Extend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Plane.Conjugate
import Mathlib.Tactic.FunProp

/-! Translate the entire commutator to the reference plane. This
identity holds before removing the heat factors. Conjugation
by time translations is polynomial on the opposite generator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Inversion.Plate

open Filter MeasureTheory UniqueCFT.Geometry.Wedge
open UniqueCFT.Modular.Inclusion (Ground)
open WallFilter.Plane (Annular Region opposite)
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {R : ℝ × ℂ → Motion H} {p : ℝ → H →L[ℂ] H}
    {G : Ground H} {V : Motion H} {l : Flow (Motion H)}
    {A B : H →L[ℂ] H} {v z : H} {r b d e q : ℝ}
    {g : Germ R p (Fin 3)}

local notation "U₀" => time R
local notation "Ω₀" => G.vacuum


omit [CompleteSpace H] in
theorem shifted_boundary (g : Germ R p (Fin 3)) (hR : Shift R)
    (z v : H) (k : Fin 3) (t : ℝ) (y : ℂ) :
    Trace.boundary g z v k (t,y) =
      Trace.trace g (U₀ (-t) z) (U₀ (-t) v) k y := by
  have h₁ (w : H) : U₀ (-t) (R (t,y) w) = R (0,y) w := by
    change (R (-t,0) * R (t,y)) w = _
    rw [← hR.add,Prod.mk_add_mk,neg_add_cancel,zero_add]
  have h₂ (w : H) : R (-(0,y)) (U₀ (-t) w) = R (-(t,y)) w := by
    change (R (-(0,y)) * R (-t,0)) w = _
    rw [← hR.add,show (-(0,y) + (-t,0) : ℝ × ℂ) = -(t,y) by simp]
  unfold Trace.trace Trace.boundary
  refine congrArg (limUnder (𝓝[>] (0:ℝ))) (funext fun s => ?_)
  rw [Trace.matrix,Trace.matrix,← (U₀ (-t)).inner_map_map z,h₁,h₂]

theorem shifted_current (g : Germ R p (Fin 3)) (hR : Shift R)
    {Ω : H} (hΩ : ∀ t, U₀ t Ω = Ω) (z : H) (A : H →L[ℂ] H) (k : Fin 3) (t : ℝ) (y : ℂ) :
    Trace.current g z A Ω k (t,y) =
      Trace.jump g (U₀ (-t) z) (moved U₀ A (-t)) Ω k y := by
  have ha : moved U₀ A (-t) Ω = U₀ (-t) (A Ω) := by
    simpa only [hΩ] using moved_apply (U := U₀) (X := A) (-t) Ω
  have hs : (moved U₀ A (-t)).adjoint = moved U₀ A.adjoint (-t) :=
    (map_star (U₀ (-t)).conjStarAlgEquiv A).symm
  rw [Trace.current,Trace.jump,shifted_boundary g hR,shifted_boundary g hR,ha,hs,
    moved_apply,hΩ]

theorem shifted_mass (g : Germ R p (Fin 3)) (hR : Shift R)
    {Ω : H} (hΩ : ∀ t, U₀ t Ω = Ω) (B A : H →L[ℂ] H) (q t : ℝ) :
    Trace.Scale.mass q (Trace.current g (B Ω) A Ω) t =
      ∫ y, (plateAt q y * ‖y‖^2) •
        Trace.jump g (moved U₀ B (-t) Ω) (moved U₀ A (-t)) Ω 0 y := by
  have hb : moved U₀ B (-t) Ω = U₀ (-t) (B Ω) := by
    simpa only [hΩ] using moved_apply (U := U₀) (X := B) (-t) Ω
  rw [hb,Trace.Scale.mass]
  exact integral_congr_ae (.of_forall fun y => congrArg (Trace.Scale.weight q y • ·)
    (shifted_current g hR hΩ (B Ω) A 0 t y))

def trajectory (R : ℝ × ℂ → Motion H) (V : Motion H) (x : H) (t : ℝ) :=
  time R t (energy (opposite (time R) V) (time R (-t) x))

theorem continuous_trajectory (h : Region G U₀ V l) (hA : Annular G U₀ V l r b A) :
    Continuous (trajectory R V (A Ω₀)) := by
  have hpoly (t : ℝ) := hA.conjugate_energy h (-t)
  simp only [neg_neg] at hpoly
  unfold trajectory
  rw [funext hpoly]
  fun_prop

theorem trajectory_pair (h : Region G U₀ V l) (A B : H →L[ℂ] H) (t : ℝ) :
    ⟪moved U₀ B (-t) Ω₀, energy (opposite U₀ V) (moved U₀ A (-t) Ω₀)⟫_ℂ =
      ⟪B Ω₀,trajectory R V (A Ω₀) t⟫_ℂ := by
  have hu (X : H →L[ℂ] H) : moved U₀ X (-t) Ω₀ = U₀ (-t) (X Ω₀) := by
    simpa only [h.fixed] using moved_apply (U := U₀) (X := X) (-t) Ω₀
  rw [hu,hu,trajectory,← (U₀ t).inner_map_map (U₀ (-t) (B Ω₀))]
  have he : U₀ t (U₀ (-t) (B Ω₀)) = B Ω₀ := by
    change (U₀ t * U₀ (-t)) (B Ω₀) = _
    rw [← h.group.add,add_neg_cancel,h.group.zero]
    rfl
  rw [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Inversion.Plate
end
