module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Inversion.Plate.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Plane.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Plane.Dense
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Use a common time interval for all vectors prepared at a
fixed pair of radii. This permits taking a Hilbert-space closure
after smearing, without a uniform bound on the local operators. -/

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


theorem spread (g : Germ R p (Fin 3)) (hR : Shift R)
    (hT : ∀ a, 0 ≤ a → ∀ x v, p a (R x v) = R x (p a v))
    (hc : Clock U₀ p) (hsym : ∀ a, 0 < a → ∀ v w, ⟪p a v,w⟫_ℂ = ⟪v,p a w⟫_ℂ)
    (h : Region G U₀ V l)
    (hr : 0 < r) (hb : 0 < b) (hq : 2*r ≤ q) (hA : Annular G U₀ V l r b A)
    (hl : ∀ {d e : ℝ} {X Y : H →L[ℂ] H}, Annular G U₀ V l (2*r) (2*b) X →
      0 < d → 0 < e → d ≤ 1/(256*(2*b)) → Annular G U₀ V l d e Y →
      (∫ y, (plateAt q y * ‖y‖^2) • Trace.jump g (Y Ω₀) X Ω₀ 0 y) =
        ⟪Y Ω₀,energy (opposite U₀ V) (X Ω₀)⟫_ℂ)
    (hz : z ∈ orbit U₀) :
    Trace.Scale.mass q (Trace.current g z A Ω₀) =ᶠ[𝓝 (0:ℝ)]
      fun t => ⟪z,trajectory R V (A Ω₀) t⟫_ℂ := by
  let d := 1/(1024*b)
  have hd : 0 < d := by unfold d; positivity
  have hb' : 0 < 16/d := by positivity
  have hs : 2*d ≤ 1/(256*(2*b)) := by
    unfold d
    rw [show 1024*b = 2*(256*(2*b)) by ring,← mul_div_assoc,mul_div_mul_left _ _ two_ne_zero]
  let Z := {v | ∃ B, Annular G U₀ V l d (16/d) B ∧ B Ω₀ = v}
  have hZ : Dense Z := h.dense_annular hd
  have hv := fixed_orbit h.fixed
  have h₀ : Z ⊆ orbit U₀ := by
    rintro _ ⟨B,hB,rfl⟩
    exact smooth_orbit (hB.direct h) hv
  have hm : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa only [neg_zero] using (continuous_neg.tendsto (0:ℝ))
  have ht : ∀ᶠ t in 𝓝 (0:ℝ), ∀ u ∈ Z,
      Trace.Scale.mass q (Trace.current g u A Ω₀) t = ⟪u,trajectory R V (A Ω₀) t⟫_ℂ := by
    filter_upwards [hm.eventually (h.small_annular hr hb),hm.eventually (h.small_annular hd hb')]
      with t ha' hB'
    rintro _ ⟨B,hB,rfl⟩
    rw [shifted_mass g hR h.fixed,hl (ha' A hA) (by positivity) (by positivity) hs (hB' B hB)]
    exact trajectory_pair h A B t
  exact extend g hR hT hc hsym (hA.direct h) hv hZ h₀
    (continuous_trajectory h hA) ((by positivity : 0 < 2*r).trans_le hq) ht hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Inversion.Plate
end
